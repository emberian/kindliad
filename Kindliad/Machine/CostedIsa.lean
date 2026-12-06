/-!
# Costed Authoritative ISA and Process Model

Process-level wrapper around an authoritative target ISA (such as OpenTheory-imported L3
`arm8`/`x64` or Sail-generated Lean models), adding the three properties that raw ISA semantics
omit and that a verified native JIT requires:

1. **W^X Page Protection (`PagePerm`):** pages are `readOnly`, `readWrite`, or `readExec`,
   structurally excluding simultaneous write and execute permissions. Raw OS permission requests
   with both `write` and `exec` set are rejected (`rwxPage_rejected`, `mprotect_rwx_rejected`).
2. **Explicit Instruction-Cache Coherence (`icacheClean`):** every memory store marks the written
   byte dirty in the instruction cache, and instruction fetch from any dirty byte traps (`none`)
   until an explicit `flushIcache` succeeds (`dirtyIcache_traps`, `writeThenExecWithoutFlush_traps`).
3. **Cache-Hierarchy Step Latency (`stepCycles`) & Memory Frame Preservation (`FramePreserved`):**
   every step charges microarchitectural cycles distinguishing L1/ALU hits from L2/DRAM/I-cache
   misses and preserves all bytes outside the allowed writable region.

On top of this trusted bottom sits the two-layer **MicroISA + `BridgeSound`** separation: higher
compiler and JIT proofs reason exclusively over an untrusted algebraic `MicroISA`, while
`BridgeSound` discharges each instruction form once against the authoritative `CostedIsa.step`.
-/

namespace Kindliad.Machine

/-! ## 1. W^X Page Permissions and Memory Addressing -/

/-- Standard 4 KiB virtual memory page size in bytes. -/
abbrev pageSize : Nat := 4096

/-- Page index of a byte address. -/
@[inline] def pageOf (addr : Nat) : Nat := addr / pageSize

/-- Page protection enforcing W^X by construction: a mapped page is never simultaneously writable
and executable. -/
inductive PagePerm where
  | readOnly
  | readWrite
  | readExec
  deriving DecidableEq, Repr, Inhabited

namespace PagePerm

@[inline] def canRead : PagePerm → Bool
  | .readOnly | .readWrite | .readExec => true

@[inline] def canWrite : PagePerm → Bool
  | .readWrite => true
  | .readOnly | .readExec => false

@[inline] def canExec : PagePerm → Bool
  | .readExec => true
  | .readOnly | .readWrite => false

/-- Structural W^X invariant: no `PagePerm` permits both writing and execution. -/
theorem not_write_and_exec (p : PagePerm) : ¬ (p.canWrite = true ∧ p.canExec = true) := by
  cases p <;> decide

end PagePerm

/-- Raw OS page-protection request bits (e.g., arguments to `mmap`/`mprotect`). -/
structure RawPerm where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Validate a raw protection request against W^X. Rejects any RWX request (`write ∧ exec`) as well
as non-readable mappings. -/
def PagePerm.ofRaw? (rp : RawPerm) : Option PagePerm :=
  if rp.write && rp.exec then none
  else if !rp.read then none
  else if rp.exec then some .readExec
  else if rp.write then some .readWrite
  else some .readOnly

/-- Floor theorem: any raw page protection request setting both `write` and `exec` is rejected. -/
theorem rwxPage_rejected (rp : RawPerm) (hw : rp.write = true) (hx : rp.exec = true) :
    PagePerm.ofRaw? rp = none := by
  simp [PagePerm.ofRaw?, hw, hx]

/-- Virtual page table mapping each page index to its W^X permission, or `none` if unmapped. -/
abbrev PageTable := Nat → Option PagePerm

/-- Byte-addressed virtual memory. -/
abbrev ByteMem := Nat → UInt8

/-- Contiguous half-open byte interval `[base, base + size)`. -/
structure MemRegion where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr, Inhabited

def MemRegion.contains (r : MemRegion) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.base + r.size

/-- Memory frame preservation: every byte outside `writable` is untouched between `m1` and `m2`. -/
def FramePreserved (writable : Nat → Prop) (m1 m2 : ByteMem) : Prop :=
  ∀ a, ¬ writable a → m2 a = m1 a

theorem FramePreserved.refl (writable : Nat → Prop) (m : ByteMem) :
    FramePreserved writable m m :=
  fun _ _ => rfl

theorem FramePreserved.trans {writable : Nat → Prop} {m1 m2 m3 : ByteMem}
    (h12 : FramePreserved writable m1 m2) (h23 : FramePreserved writable m2 m3) :
    FramePreserved writable m1 m3 :=
  fun a ha => (h23 a ha).trans (h12 a ha)

theorem FramePreserved.mono {w1 w2 : Nat → Prop} {m1 m2 : ByteMem}
    (hsub : ∀ a, w1 a → w2 a) (hf : FramePreserved w1 m1 m2) :
    FramePreserved w2 m1 m2 :=
  fun a ha => hf a (fun h1 => ha (hsub a h1))

/-- Byte slice `bs` is stored verbatim at `[addr, addr + bs.size)` in `mem`. -/
def bytesAt (mem : ByteMem) (addr : Nat) (bs : ByteArray) : Prop :=
  ∀ i (hi : i < bs.size), mem (addr + i) = bs[i]

/-- Every byte in `[addr, addr + len)` lies on a `readExec` page. -/
def rangeExecutable (pages : PageTable) (addr len : Nat) : Prop :=
  ∀ i, i < len → pages (pageOf (addr + i)) = some .readExec

/-- Every byte in `[addr, addr + len)` is clean in the instruction cache. -/
def rangeClean (clean : Nat → Bool) (addr len : Nat) : Prop :=
  ∀ i, i < len → clean (addr + i) = true

/-- Every byte in `[addr, addr + len)` lies on a `readWrite` page. -/
def rangeWritable (pages : PageTable) (addr len : Nat) : Prop :=
  ∀ i, i < len → pages (pageOf (addr + i)) = some .readWrite

/-! ## 2. Process State, Memory Operations, W^X `mprotect`, and I-Cache Flush -/

/-- Process-level machine state parameterized by the target ISA's register file `Regs`. -/
structure ProcState (Regs : Type) where
  /-- Target architectural register file (e.g., general-purpose registers and status flags). -/
  regs : Regs
  /-- Program counter (byte address of the next instruction fetch). -/
  pc : Nat
  /-- Hardware stack pointer (byte address). -/
  sp : Nat
  /-- Byte-addressed virtual memory. -/
  mem : ByteMem
  /-- Per-page W^X protection table. -/
  pages : PageTable
  /-- Explicit instruction-cache coherence map: `false` on any byte modified since the last
  `flushIcache`, causing instruction fetch from that byte to trap. -/
  icacheClean : Nat → Bool
  /-- Pages currently resident in the L1 instruction/data cache working set. -/
  hotPages : List Nat

namespace ProcState

variable {Regs : Type}

/-- Write a single byte to `addr`, requiring `readWrite` permission and marking `addr` dirty in
the instruction cache. Returns `none` on a page-protection fault. -/
def writeByte? (s : ProcState Regs) (addr : Nat) (b : UInt8) : Option (ProcState Regs) :=
  if s.pages (pageOf addr) == some .readWrite then
    some
      { s with
        mem := fun a => if a == addr then b else s.mem a
        icacheClean := fun a => if a == addr then false else s.icacheClean a }
  else
    none

/-- Change the W^X permission of an already-mapped page. Rejects unmapped pages and any RWX
permission request; preserves `icacheClean` (changing to `readExec` does NOT flush the I-cache). -/
def mprotect? (s : ProcState Regs) (page : Nat) (rp : RawPerm) : Option (ProcState Regs) :=
  match s.pages page, PagePerm.ofRaw? rp with
  | some _, some perm =>
    some { s with pages := fun p => if p == page then some perm else s.pages p }
  | _, _ => none

/-- Explicit instruction-cache coherence flush (`__builtin___clear_cache` / `ic ivau` + `isb` /
`riscv_flush_icache` returning success) over `[base, base + len)`. -/
def flushIcache (s : ProcState Regs) (base len : Nat) : ProcState Regs :=
  { s with
    icacheClean := fun a =>
      if base ≤ a && a < base + len then true else s.icacheClean a }

/-- Check that `len > 0` and every byte in `[s.pc, s.pc + len)` is both `readExec` and
`icacheClean`. -/
def canFetch (s : ProcState Regs) (len : Nat) : Bool :=
  (0 < len) &&
  (List.range len).all fun i =>
    let a := s.pc + i
    (s.pages (pageOf a) == some .readExec) && s.icacheClean a

theorem canFetch_eq_true_iff (s : ProcState Regs) (len : Nat) :
    s.canFetch len = true ↔
      0 < len ∧ rangeExecutable s.pages s.pc len ∧ rangeClean s.icacheClean s.pc len := by
  unfold canFetch rangeExecutable rangeClean
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    exact ⟨hlen, fun i hi => (hall i hi).1, fun i hi => (hall i hi).2⟩
  · rintro ⟨hlen, hexec, hclean⟩
    exact ⟨hlen, fun i hi => ⟨hexec i hi, hclean i hi⟩⟩

theorem writeByte?_marks_dirty {s s' : ProcState Regs} {addr : Nat} {b : UInt8}
    (hw : s.writeByte? addr b = some s') :
    s'.icacheClean addr = false := by
  unfold writeByte? at hw
  split at hw
  · cases hw; simp
  · cases hw

theorem writeByte?_frame {s s' : ProcState Regs} {addr : Nat} {b : UInt8}
    (hw : s.writeByte? addr b = some s') :
    FramePreserved (fun a => a = addr) s.mem s'.mem := by
  unfold writeByte? at hw
  split at hw
  · cases hw
    intro a hne
    have hbeq : (a == addr) = false := beq_false_of_ne hne
    simp [hbeq]
  · cases hw

/-- Floor theorem: `mprotect?` rejects any RWX page request on any process state. -/
theorem mprotect_rwx_rejected (s : ProcState Regs) (page : Nat) (rp : RawPerm)
    (hw : rp.write = true) (hx : rp.exec = true) :
    s.mprotect? page rp = none := by
  simp [mprotect?, rwxPage_rejected rp hw hx]

theorem mprotect?_preserves_icacheClean {s s' : ProcState Regs} {page : Nat} {rp : RawPerm}
    (hm : s.mprotect? page rp = some s') :
    s'.icacheClean = s.icacheClean := by
  unfold mprotect? at hm
  cases h1 : s.pages page <;> cases h2 : PagePerm.ofRaw? rp <;> simp [h1, h2] at hm
  cases hm
  rfl

theorem flushIcache_clean (s : ProcState Regs) (base len : Nat) :
    rangeClean (s.flushIcache base len).icacheClean base len := by
  intro i hi
  simp only [flushIcache, Bool.and_eq_true, decide_eq_true_eq]
  have h1 : base ≤ base + i := Nat.le_add_right base i
  have h2 : base + i < base + len := Nat.add_lt_add_left hi base
  simp [h1, h2]

end ProcState

/-! ## 3. Cache-Hierarchy Latency Model -/

/-- Microarchitectural latency parameters distinguishing fast L1 hits from cold L2/DRAM/I-cache
misses. -/
structure CacheLatency where
  /-- Cycles for an ALU/register instruction fetched from a hot L1 I-cache page. -/
  l1HitCycles : Nat
  /-- Cycles for a cold instruction-cache / DRAM page miss. -/
  icacheMissCycles : Nat
  /-- Cycles for a cold data-cache / DRAM miss. -/
  dramMissCycles : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Reference desktop/server cache latency profile (`1` cycle L1 hit, `38` cycles cold I-cache
miss, `200` cycles DRAM data miss). -/
def CacheLatency.reference : CacheLatency where
  l1HitCycles := 1
  icacheMissCycles := 38
  dramMissCycles := 200

/-- Instruction-fetch cycle cost determined by whether the fetched page is resident in
`s.hotPages`. -/
def fetchCycles {Regs : Type} (lat : CacheLatency) (s : ProcState Regs) : Nat :=
  if pageOf s.pc ∈ s.hotPages then lat.l1HitCycles else lat.icacheMissCycles

/-! ## 4. Authoritative Costed ISA Wrapper -/

/-- Authoritative target ISA wrapped with W^X enforcement, instruction-cache coherence, and
cache-hierarchy step latency.

`rawStep` is instantiated with the authoritative ISA semantics (e.g., an OpenTheory-imported L3
`arm8`/`x64` step relation or Sail-generated Lean model). `CostedIsa.step` guards every step with
`canFetch` so executing unmapped, non-executable, or dirty code always traps (`none`). -/
structure CostedIsa (Regs : Type) where
  /-- Underlying authoritative single-instruction transition. Returns `none` on trap or halt. -/
  rawStep : ProcState Regs → Option (ProcState Regs)
  /-- Width in bytes of the instruction fetched at `s.pc`. -/
  fetchLen : ProcState Regs → Nat
  /-- Cache-hierarchy cycle cost of executing the step at `s`. -/
  stepCycles : ProcState Regs → Nat
  /-- Every `rawStep` preserves the W^X page table (`pages` changes only via `mprotect?`),
  never cleans an already-dirty I-cache byte (`icacheClean` becomes `true` only via `flushIcache`),
  and modifies memory only on `readWrite` pages while marking modified bytes dirty. -/
  rawStep_respects_wx : ∀ s s', rawStep s = some s' →
    s'.pages = s.pages ∧
    (∀ a, s.icacheClean a = false → s'.icacheClean a = false) ∧
    (∀ a, s'.mem a ≠ s.mem a →
      s.pages (pageOf a) = some .readWrite ∧ s'.icacheClean a = false)

namespace CostedIsa

variable {Regs : Type}

/-- Process-level single step: verifies W^X execute permission and I-cache cleanliness for every
byte of the fetched instruction before delegating to `rawStep`. -/
def step (I : CostedIsa Regs) (s : ProcState Regs) : Option (ProcState Regs) :=
  if s.canFetch (I.fetchLen s) then
    I.rawStep s
  else
    none

/-- Process state after `n` steps (stuttering once halted or trapped). -/
def after (I : CostedIsa Regs) : Nat → ProcState Regs → ProcState Regs
  | 0, s => s
  | n + 1, s =>
    match I.step s with
    | some s' => I.after n s'
    | none => s

/-- Total costed cycles accumulated over `n` steps (stops accumulating once halted or trapped). -/
def cyclesAfter (I : CostedIsa Regs) : Nat → ProcState Regs → Nat
  | 0, _ => 0
  | n + 1, s =>
    match I.step s with
    | some s' => I.stepCycles s + I.cyclesAfter n s'
    | none => 0

theorem after_add (I : CostedIsa Regs) (m n : Nat) (s : ProcState Regs) :
    I.after (m + n) s = I.after n (I.after m s) := by
  induction m generalizing s with
  | zero =>
    simp [after]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [after]
    cases h : I.step s with
    | some s' =>
      simpa [after, h] using ih s'
    | none =>
      clear ih
      induction n with
      | zero => rfl
      | succ j ihj =>
        simp [after, h]

theorem cyclesAfter_add (I : CostedIsa Regs) (m n : Nat) (s : ProcState Regs) :
    I.cyclesAfter (m + n) s = I.cyclesAfter m s + I.cyclesAfter n (I.after m s) := by
  induction m generalizing s with
  | zero =>
    simp [cyclesAfter, after]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [cyclesAfter, after]
    cases h : I.step s with
    | some s' =>
      simp only [ih s', Nat.add_assoc]
    | none =>
      cases n with
      | zero => simp [cyclesAfter]
      | succ j => simp [cyclesAfter, h]

/-- **Floor Theorem (`dirtyIcache_traps`):** executing an instruction with ANY dirty byte in its
fetched span `[s.pc, s.pc + fetchLen s)` traps (`none`). -/
theorem dirtyIcache_traps (I : CostedIsa Regs) (s : ProcState Regs)
    (i : Nat) (hi : i < I.fetchLen s) (hdirty : s.icacheClean (s.pc + i) = false) :
    I.step s = none := by
  unfold step
  cases hcf : s.canFetch (I.fetchLen s) with
  | false => rfl
  | true =>
    have hclean := ((s.canFetch_eq_true_iff (I.fetchLen s)).mp hcf).2.2 i hi
    rw [hdirty] at hclean
    cases hclean

/-- **Floor Theorem (`nonExecPage_traps`):** executing an instruction with ANY fetched byte outside
a `readExec` page (unmapped, `readOnly`, or `readWrite`) traps (`none`). -/
theorem nonExecPage_traps (I : CostedIsa Regs) (s : ProcState Regs)
    (i : Nat) (hi : i < I.fetchLen s) (hnoexec : s.pages (pageOf (s.pc + i)) ≠ some .readExec) :
    I.step s = none := by
  unfold step
  cases hcf : s.canFetch (I.fetchLen s) with
  | false => rfl
  | true =>
    have hexec := ((s.canFetch_eq_true_iff (I.fetchLen s)).mp hcf).2.1 i hi
    exact absurd hexec hnoexec

/-- **Floor Theorem (`writeThenExecWithoutFlush_traps`):** emitting JIT code via `writeByte?` at
`pc` and flipping the page to `readExec` via `mprotect?` without calling `flushIcache` traps on
execution, regardless of the underlying authoritative ISA. -/
theorem writeThenExecWithoutFlush_traps (I : CostedIsa Regs)
    {s0 s1 s2 : ProcState Regs} {b : UInt8}
    (hwrite : s0.writeByte? s0.pc b = some s1)
    (hmprot : s1.mprotect? (pageOf s0.pc) ⟨true, false, true⟩ = some s2)
    (hlen : 0 < I.fetchLen s2) :
    I.step s2 = none := by
  have hpc1 : s1.pc = s0.pc := by
    unfold ProcState.writeByte? at hwrite
    split at hwrite
    · cases hwrite; rfl
    · cases hwrite
  have hpc2 : s2.pc = s1.pc := by
    unfold ProcState.mprotect? at hmprot
    cases h1 : s1.pages (pageOf s0.pc) <;>
      cases h2 : PagePerm.ofRaw? ⟨true, false, true⟩ <;> simp [h1, h2] at hmprot
    cases hmprot; rfl
  have hdirty1 : s1.icacheClean s0.pc = false := ProcState.writeByte?_marks_dirty hwrite
  have hdirty2 : s2.icacheClean (s2.pc + 0) = false := by
    rw [Nat.add_zero, hpc2, hpc1, ProcState.mprotect?_preserves_icacheClean hmprot]
    exact hdirty1
  exact I.dirtyIcache_traps s2 0 hlen hdirty2

/-- Every successful `CostedIsa.step` preserves the W^X page table (`pages`). -/
theorem step_preserves_pages (I : CostedIsa Regs) {s s' : ProcState Regs}
    (hstep : I.step s = some s') :
    s'.pages = s.pages := by
  unfold step at hstep
  split at hstep
  · exact (I.rawStep_respects_wx s s' hstep).1
  · cases hstep

/-- Every successful `CostedIsa.step` preserves dirty I-cache markers: no user-space instruction
can clean a dirty byte without an explicit `ProcState.flushIcache`. -/
theorem step_preserves_dirty (I : CostedIsa Regs) {s s' : ProcState Regs} {a : Nat}
    (hstep : I.step s = some s') (hdirty : s.icacheClean a = false) :
    s'.icacheClean a = false := by
  unfold step at hstep
  split at hstep
  · exact (I.rawStep_respects_wx s s' hstep).2.1 a hdirty
  · cases hstep

/-- Across arbitrarily many `CostedIsa.after` steps, any dirty I-cache byte stays dirty unless
an explicit `ProcState.flushIcache` is invoked outside `step`. -/
theorem after_preserves_dirty (I : CostedIsa Regs) (n : Nat) (s : ProcState Regs) {a : Nat}
    (hdirty : s.icacheClean a = false) :
    (I.after n s).icacheClean a = false := by
  induction n generalizing s with
  | zero => exact hdirty
  | succ k ih =>
    simp only [after]
    cases h : I.step s with
    | some s' => exact ih s' (I.step_preserves_dirty h hdirty)
    | none => exact hdirty

/-- Every successful `CostedIsa.step` preserves memory outside `readWrite` pages. -/
theorem step_preserves_nonWritable (I : CostedIsa Regs) {s s' : ProcState Regs}
    (hstep : I.step s = some s') :
    FramePreserved (fun a => s.pages (pageOf a) = some .readWrite) s.mem s'.mem := by
  unfold step at hstep
  split at hstep
  · intro a hnw
    by_cases heq : s'.mem a = s.mem a
    · exact heq
    · exact absurd ((I.rawStep_respects_wx s s' hstep).2.2 a heq).1 hnw
  · cases hstep

end CostedIsa

/-! ## 5. Two-Layer Bridge Pattern (`MicroISA` + `BridgeSound`) -/

/-- Untrusted algebraic micro-ISA layer.
Higher-level compiler and JIT proofs reason over `Instr`, `encode`, and `sem` without unfolding the
authoritative ISA transition; soundness is established once per instruction form by `BridgeSound`. -/
structure MicroISA (Regs : Type) where
  /-- Algebraic syntax of the target instruction subset emitted by the JIT and crypto kernels. -/
  Instr : Type
  /-- Encoder mapping an instruction to its exact target machine-code byte sequence. -/
  encode : Instr → ByteArray
  /-- Every encoded instruction has positive byte length. -/
  encode_nonempty : ∀ instr, 0 < (encode instr).size
  /-- Abstract single-instruction operational semantics over process states. -/
  sem : Instr → ProcState Regs → Option (ProcState Regs)

/-- Per-instruction soundness obligation linking an untrusted `MicroISA` to an authoritative
`CostedIsa`: whenever `instr`'s encoded bytes lie at `s.pc` in `readExec`, `icacheClean` memory and
architectural preconditions `ArchOk s` hold, the authoritative `I.step s` transitions to the exact
`M.sem instr s` post-state and preserves all memory outside `writable s`. -/
def BridgeSound {Regs : Type} (I : CostedIsa Regs) (M : MicroISA Regs)
    (ArchOk : ProcState Regs → Prop)
    (writable : ProcState Regs → Nat → Prop) : Prop :=
  ∀ (instr : M.Instr) (s s' : ProcState Regs),
    ArchOk s →
    bytesAt s.mem s.pc (M.encode instr) →
    rangeExecutable s.pages s.pc (M.encode instr).size →
    rangeClean s.icacheClean s.pc (M.encode instr).size →
    M.sem instr s = some s' →
    I.step s = some s' ∧ FramePreserved (writable s) s.mem s'.mem

/-- One-step lifting lemma: under `BridgeSound`, a `MicroISA` step realizes one authoritative
`CostedIsa` step, accounts for `I.stepCycles s`, and preserves the memory frame. -/
theorem BridgeSound.step_one {Regs : Type} {I : CostedIsa Regs} {M : MicroISA Regs}
    {ArchOk : ProcState Regs → Prop} {writable : ProcState Regs → Nat → Prop}
    (hb : BridgeSound I M ArchOk writable)
    {instr : M.Instr} {s s' : ProcState Regs}
    (hok : ArchOk s)
    (hbytes : bytesAt s.mem s.pc (M.encode instr))
    (hexec : rangeExecutable s.pages s.pc (M.encode instr).size)
    (hclean : rangeClean s.icacheClean s.pc (M.encode instr).size)
    (hsem : M.sem instr s = some s') :
    I.after 1 s = s' ∧
    I.cyclesAfter 1 s = I.stepCycles s ∧
    FramePreserved (writable s) s.mem s'.mem := by
  obtain ⟨hstep, hframe⟩ := hb instr s s' hok hbytes hexec hclean hsem
  refine ⟨?_, ?_, hframe⟩
  · simp [CostedIsa.after, hstep]
  · simp [CostedIsa.cyclesAfter, hstep]

/-- Straight-line trace lifting: any sequence of `MicroISA` instructions backed by `BridgeSound`
whose writable region is invariant along the run composes into a multi-step authoritative
`CostedIsa.after` run with exact frame preservation. -/
theorem BridgeSound.lift_list {Regs : Type} {I : CostedIsa Regs} {M : MicroISA Regs}
    {ArchOk : ProcState Regs → Prop} {writable : Nat → Prop}
    (hb : BridgeSound I M ArchOk (fun _ => writable)) :
    ∀ (instrs : List M.Instr) (s s' : ProcState Regs),
      (∀ (k : Nat) (hk : k < instrs.length),
        let sk := I.after k s
        let instr := instrs[k]
        ArchOk sk ∧
        bytesAt sk.mem sk.pc (M.encode instr) ∧
        rangeExecutable sk.pages sk.pc (M.encode instr).size ∧
        rangeClean sk.icacheClean sk.pc (M.encode instr).size ∧
        M.sem instr sk = some (I.after (k + 1) s)) →
      I.after instrs.length s = s' →
      FramePreserved writable s.mem s'.mem := by
  intro instrs
  induction instrs with
  | nil =>
    intro s s' _ hfin
    simp [CostedIsa.after] at hfin
    subst hfin
    exact FramePreserved.refl writable s.mem
  | cons instr rest ih =>
    intro s s' hall hfin
    have h0 := hall 0 (by simp)
    simp only [CostedIsa.after, List.getElem_cons_zero] at h0
    obtain ⟨hok0, hbytes0, hexec0, hclean0, hsem0⟩ := h0
    have h1 := hb instr s (I.after 1 s) hok0 hbytes0 hexec0 hclean0 (by
      simpa [CostedIsa.after] using hsem0)
    obtain ⟨hstep0, hframe0⟩ := h1
    have hs1 : I.after 1 s = match I.step s with | some st => st | none => s := rfl
    rw [hstep0] at hs1
    have hrest :
        ∀ (k : Nat) (hk : k < rest.length),
          let sk := I.after k (I.after 1 s)
          let ins := rest[k]
          ArchOk sk ∧
          bytesAt sk.mem sk.pc (M.encode ins) ∧
          rangeExecutable sk.pages sk.pc (M.encode ins).size ∧
          rangeClean sk.icacheClean sk.pc (M.encode ins).size ∧
          M.sem ins sk = some (I.after (k + 1) (I.after 1 s)) := by
      intro k hk
      have hk' := hall (k + 1) (by simp; omega)
      have ha1 : I.after (k + 1) s = I.after k (I.after 1 s) := by
        rw [Nat.add_comm, CostedIsa.after_add]
      have ha2 : I.after (k + 1 + 1) s = I.after (k + 1) (I.after 1 s) := by
        rw [Nat.add_comm (k + 1) 1, CostedIsa.after_add]
      simpa only [List.getElem_cons_succ, ha1, ha2] using hk'
    have hfin' : I.after rest.length (I.after 1 s) = s' := by
      have ha : I.after (rest.length + 1) s = I.after rest.length (I.after 1 s) := by
        rw [Nat.add_comm, CostedIsa.after_add]
      simpa [ha] using hfin
    exact FramePreserved.trans hframe0 (ih (I.after 1 s) s' hrest hfin')

end Kindliad.Machine
