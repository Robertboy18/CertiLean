/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Encoding
public import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# Increments that write only counted objects

`lean_inc_ref_n(o, n)` leaves a zero `m_rc` word as it is: `RcModel.incRefN 0 n = 0`, so the
memory effect `RefCountRuntimeLayer.IncrementMemory` takes its no-store case and needs no
writable count word.  An uncounted object (a static one in read-only memory) encodes the word 0
(`RefCount.Encodes`), so an increment of an object has a memory effect as soon as the word is
writable whenever the object is counted.

* `RefCountRuntimeLayer.IncrementMemory.of_count_zero`: at a zero count word every increment
  leaves memory unchanged.
* `RefCountRuntimeLayer.exists_incrementMemory_of_encodes`: an increment of an object whose
  count word encodes `references` has a memory effect when the word is writable for a counted
  `references`.

Both hold for every memory, block, count and increment.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime

/-- At a zero count word, an increment by any `n` leaves memory as it is. -/
theorem IncrementMemory.of_count_zero {memory : Memory.State} {block : Block} {n : USize}
    (read : DecRef.CountAt memory block Offset.zero 0) :
    IncrementMemory memory block n memory :=
  ⟨0, read, Or.inr ⟨RcModel.incRefN_zero n, rfl⟩⟩

/--
An increment by `n` of an object whose count word holds `rc`, encoding `references`, has a
memory effect when the word is writable for every counted `references`: an uncounted object
holds 0, which the increment does not change.
-/
theorem exists_incrementMemory_of_encodes {memory : Memory.State} {block : Block} {n : USize}
    {references : RefCount} {rc : Int32}
    (count : DecRef.CountAt memory block Offset.zero rc)
    (encodes : references.Encodes rc)
    (writable : references ≠ .uncounted → memory.validAccess .int32 block 0 .writable = true) :
    ∃ finalMemory, IncrementMemory memory block n finalMemory := by
  by_cases uncounted : references = .uncounted
  · subst uncounted
    have zero : rc = 0 := encodes
    subst zero
    exact ⟨memory, IncrementMemory.of_count_zero count⟩
  · exact exists_incrementMemory count (writable uncounted)

end CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
