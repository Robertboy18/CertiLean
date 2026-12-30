/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Array
public import CertiLean.EndToEnd.Evaluation.Cached.View
public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Source.Claim.ArrayRep

/-! # The returned value in the final Clight memory -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

/-- The pointer field of a constructor or the element slot of an array. -/
def readEdge (ids : ProjectionHeaderClight.Identifiers) (m : Memory.State)
    (block : Block) : Edge → Option Value
  | .field i => Memory.dereferenceLocation ids.objectPointerType m block
      (Layout.constructorObjectFieldOffset i) .full
  | .element i => m.load .int64 block ((arrayDataOffset + 8 * i : Nat) : Int)

/-- Follow a path from the return register. Each intermediate word must be a
pointer to the start of its object. -/
def walk (ids : ProjectionHeaderClight.Identifiers) (m : Memory.State) (v : Value) :
    Path → Option Value
  | [] => some v
  | edge :: p => do
    let .pointer b offset ← walk ids m v p | none
    if offset = Offset.zero then readEdge ids m b edge else none

/-- Observe the unique contents determined by a memory representation.
The result depends only on the final block and return word. -/
noncomputable def readPiece {A : Type} (rep : MemRep A) (piece : A → Piece)
    (m : Memory.State) (v : Value) : Option Piece := by
  classical
  exact if h : ∃ x, rep.holds m x v then some (piece h.choose) else none

/-- Functionality of the representation forces the observed contents. -/
theorem readPiece_of_holds {A : Type} {rep : MemRep A} {piece : A → Piece}
    {m : Memory.State} {v : Value} {x : A} (holds : rep.holds m x v) :
    readPiece rep piece m v = some (piece x) := by
  unfold readPiece
  split
  next h => rw [rep.functional m _ _ v h.choose_spec holds]
  next h => exact (h ⟨x, holds⟩).elim

/-- Read the unique UTF-8 string with these bytes, header and size fields. -/
noncomputable def stringAt (m : Memory.State) (v : Value) : Option Piece :=
  readPiece stringObjectRep .text m v

/-- The header and byte loads of a string determine the result of the read. -/
theorem stringAt_of_holds {m : Memory.State} {v : Value} {str : String}
    (holds : stringObjectRep.holds m str v) : stringAt m v = some (.text str) :=
  readPiece_of_holds holds

/-- No tag or length comes from the source state. All observations
inspect the returned word or memory reachable from it. -/
noncomputable def observe (m : Memory.State) (v : Value) (r : Read) : Option Piece := do
  match v with
  | .long w =>
    match r with
    | .head => if w.toNat % 2 = 1 then some (.tagged (w.toNat / 2)) else none
    | _ => none
  | .pointer b offset =>
    if offset ≠ Offset.zero then return ← none
    match r with
    | .head =>
      let .int tag ← Memory.dereferenceLocation ProjectionHeaderClight.signedIntType m b
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) | none
      some (.ctor tag.toNat)
    | .size =>
      let .long n ← m.load .int64 b 8 | none
      some (.size n.toNat)
    | .text => stringAt m (.pointer b offset)
    | .elements k => readPiece k.rep (.elements k) m (.pointer b offset)
    | .word n i =>
      let .long w ← m.load .int64 b (Int.ofNat (8 + 8 * (n + i))) | none
      some (.scalar w.toNat)
    | .byte n i =>
      let .int w ← m.load .int8Unsigned b (Int.ofNat (8 + 8 * n + i)) | none
      some (.scalar w.toNat)
    | .flag fields =>
      let .int w ← m.load .int8Unsigned b (Int.ofNat (8 + 8 * fields)) | none
      boolean w.toNat
  | _ => none

/-- A view determined solely by the final Clight state. -/
noncomputable def memory (ids : ProjectionHeaderClight.Identifiers)
    (m : Memory.State) (v : Value) : View :=
  fun path r => (walk ids m v path).bind fun field => observe m field r

/-- Read the result by the same decoder for all calls. Equal final words in
equal memories cannot represent two different source values. -/
noncomputable def Decoder.result {A : Type} (d : Decoder A)
    (ids : ProjectionHeaderClight.Identifiers) : MemRep A where
  holds m a v := d.run (memory ids m v) = some a
  functional _ _ _ _ first second := Option.some.inj (first.symm.trans second)

end CertiLean.EndToEnd.Cached
