/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayReserve
public import CertiLean.Contract.Scalar.Write

/-!
# Releasing the old buffer after copying

A scalar array has no children. The ordinary reference-count rules therefore
release at most one block. If its count survives, the bytes stay available.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (byteArrayRep)

/-- The old block is the only block touched by the decrement. A surviving array
has the new count, the old capacity and exactly the same payload. -/
structure Dropped (m out : Memory.State) (b : Block) (c : Nat) (rc : Int32) (xs : List UInt8) :
    Prop where
  release : DecRefRuntimeLayer.Release m b out
  frontier : out.nextBlock = m.nextBlock
  agrees : ∀ q, q ≠ b → m.AgreesAt out q
  survives : ∀ r, CertiLean.Runtime.RcModel.decRef rc = some r →
    Buffer out b c r ∧ byteArrayRep.holds out xs (.pointer b Offset.zero)

variable {m out : Memory.State} {b : Block} {c : Nat} {xs : List UInt8} {rc : Int32}

/-- A counted byte buffer supplies the tag, element width and allocation size read at release. -/
theorem Buffer.special {m : Memory.State} {b : Block} {c : Nat} {rc : Int32}
    (buf : Buffer m b c rc) (owned : rc ≠ 0) : SpecialHeader .scalarArray m b :=
  (Buffer.space.mp buf).special owned

/-- Every readable scalar buffer can be released after its live bytes are copied.
This includes persistent buffers and count words on which decrement is stopped. -/
theorem drop (buf : Buffer m b c rc) (held : byteArrayRep.holds m xs (.pointer b Offset.zero)) :
    ∃ out, Dropped m out b c rc xs := by
  obtain ⟨out, step⟩ := (Buffer.space.mp buf).release
  refine ⟨out, step.release, step.frontier, step.agrees, fun r found => ?_⟩
  obtain ⟨survives, data⟩ := step.buffer (Buffer.space.mp buf) held found
  exact ⟨Buffer.space.mpr survives, data⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite
