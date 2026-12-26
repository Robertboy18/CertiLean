/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.Covered.ScalarJoinsCheck

/-!
# The counted scalar projection step at the scalar areas

`LocatedEntryRelation.countedScalarProjectionLetRecursiveWith` takes a further entry premise
`extra` that gives `ScalarHeapReady` (`scalarReady`) and survives a `let` run as a call and an
assignment (`keeps`). At `extra := ScalarHeapReady` both premises hold: `scalarReady` is the
identity and `keeps` is `ScalarHeapReady.keepsLetAssign`.

`CoveredScalarJoinsReady.scalarProjection` takes a scalar field read before a ready body: its
premises hold at the `Bool` field read `let y := sproj[2, 0] x` of a structure with two object
fields (the read of `done` in `{ r with text := s }`), at the fact `True`.

After a scalar field read no state meets `ConstructorsTagged` (the read binds `.scalar`), but every
state that met it meets `ObjectsTagged context` after the write of the scalar to a local of no
object type (`ObjectsTagged.write_scalarLocal`), where a local of object type still holds a
constructor value and none holds an unboxed scalar (`ObjectsTagged.objectLocalsBoxed`). A scalar
field read to such a local keeps `ScalarJoinsFact` (`ScalarJoinsFact.write`), the premise
`factWrite` of `CoveredScalarJoinsReady.scalarProjection` at that fact, and a read that passes its
checks before a body that is no `let` and passes `checkCoveredJoins` passes `checkScalarJoins`.
-/

namespace CertiLeanTest.Heap.CountedScalarProj

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The premise `scalarReady` at `extra := ScalarHeapReady`. -/
example : ∀ {allocation state memory},
    ScalarHeapReady allocation state memory → ScalarHeapReady allocation state memory :=
  fun held => held

/-- The premise `keeps` at `extra := ScalarHeapReady`. -/
example : KeepsLetAssign ScalarHeapReady :=
  ScalarHeapReady.keepsLetAssign

/-- A state meeting `ConstructorsTagged` meets `ObjectsTagged` after the write of a scalar read
to a local of no object type. -/
example {context : CertiLean.EmitC.Direct.Context} {state : CertiLean.Runtime.State}
    {y : Lean.FVarId} {scalar : CertiLean.Runtime.Scalar} (tagged : ConstructorsTagged state)
    (scalarLocal : ScalarLocal context y) :
    ObjectsTagged context (state.write y (.scalar scalar)) :=
  tagged.objectsTagged.write_scalarLocal scalarLocal

/-- The tagged value `.tagged 1` keeps `ObjectsTagged` when it is written to a local. -/
example {context : CertiLean.EmitC.Direct.Context} {state : CertiLean.Runtime.State}
    {y : Lean.FVarId} (tagged : ObjectsTagged context state) :
    ObjectsTagged context (state.write y (.tagged 1)) :=
  tagged.write fun _ _ _ => .tagged 1 (by decide)

/-- An object field read after a scalar read keeps `ObjectsTagged`. -/
example {context : CertiLean.EmitC.Direct.Context} {state : CertiLean.Runtime.State}
    {y z : Lean.FVarId} {scalar : CertiLean.Runtime.Scalar} {index : Nat}
    {object result : CertiLean.Runtime.Value} (tagged : ConstructorsTagged state)
    (scalarLocal : ScalarLocal context y)
    (projection :
      CertiLean.Runtime.ObjectProjection index object (state.write y (.scalar scalar))
        (state.write y (.scalar scalar)) result) :
    ObjectsTagged context ((state.write y (.scalar scalar)).write z result) :=
  (tagged.objectsTagged.write_scalarLocal scalarLocal).write_projection projection

/-- At `ObjectsTagged` a local of object type holds a constructor value, and no local of object
type holds an unboxed scalar (`ObjectsTagged.objectLocalsBoxed`, here at `owned := [x]`). -/
example {context : CertiLean.EmitC.Direct.Context} {state : CertiLean.Runtime.State}
    {x : Lean.FVarId} {type : Lean.Expr} {value : CertiLean.Runtime.Value}
    (tagged : ObjectsTagged context state) (lookup : context.localType x = some type)
    (objectType : CertiLean.EmitC.Direct.isObjectType type = true)
    (read : state.read x = some value) :
    ObjectTagDiscriminant state value ∧ ObjectLocalsBoxed context [x] state :=
  ⟨tagged.locals read lookup objectType, tagged.objectLocalsBoxed⟩

section ScalarJoins

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- A local of type `UInt8` has no object type: an instance of the premise `scalarLocal`. -/
example {context : Direct.Context} {y : FVarId}
    (lookup : context.localType y = some ScalarFieldType.uint8.supported.expr) :
    ScalarLocal context y := by
  intro type found
  rw [lookup] at found
  cases found
  have uint8 : SupportedType.ofExpr? ScalarFieldType.uint8.supported.expr = some .uint8 :=
    SupportedType.ofExpr?_eq_some_iff.mpr rfl
  simp [Direct.isObjectType, uint8]

/-- The premises of `CoveredScalarJoinsReady.scalarProjection` at a `Bool` field read
`let y := sproj[2, 0] x` (after two object fields) and the fact `True`. -/
example {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {objectId : FVarId}
    (valueShape : declaration.value = .sproj 2 0 objectId)
    (typed : declaration.type = ScalarFieldType.uint8.supported.expr)
    (nextReady :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom (fun _ => True) next) :
    CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom (fun _ => True)
      (.let declaration next) :=
  .scalarProjection (fieldType := .uint8) valueShape typed.symm (Nat.zero_mod _) (by decide)
    (fun _ _ => trivial) nextReady

/-- `ScalarJoinsFact.write` at `ObjectsTagged.write_scalarLocal` is the premise `factWrite` of
`CoveredScalarJoinsReady.scalarProjection` at `ScalarJoinsFact` with no known layouts and no
selected arm, where `unshaped` and `unselected` hold of every local. -/
example {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    {objectId : FVarId} (valueShape : declaration.value = .sproj 2 0 objectId)
    (typed : declaration.type = ScalarFieldType.uint8.supported.expr)
    (scalarLocal : ScalarLocal directContext declaration.fvarId)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom
        (ScalarJoinsFact directContext primitives frame owned (fun _ => none) []) next) :
    CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom
      (ScalarJoinsFact directContext primitives frame owned (fun _ => none) [])
      (.let declaration next) :=
  .scalarProjection (fieldType := .uint8)
    (nextFact := ScalarJoinsFact directContext primitives frame owned (fun _ => none) [])
    valueShape typed.symm (Nat.zero_mod _) (by decide)
    (fun held _ => held.write fresh (fun _ _ known => by cases known)
      (fun _ member => by cases member) (held.tagged.write_scalarLocal scalarLocal)) nextReady

/-- Every state of `JoinsFact` meets `ScalarJoinsFact`. -/
example {owned : List FVarId}
    {layoutsOf : FVarId → Option (List CertiLean.Simulation.Concrete.Heap.ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {frame : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (held : JoinsFact directContext primitives frame owned layoutsOf selected state) :
    ScalarJoinsFact directContext primitives frame owned layoutsOf selected state :=
  held.scalarJoinsFact

/-- The default arm of a `cases` is selected in every state (`AltSelected` is `True`), so it keeps
`ScalarJoinsFact` with no pair added. -/
example {owned : List FVarId}
    {layoutsOf : FVarId → Option (List CertiLean.Simulation.Concrete.Heap.ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {frame : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {discriminant : FVarId} {code : Code .impure}
    (held : ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) :
    ScalarJoinsFact directContext primitives frame owned layoutsOf
      (selectedBy discriminant (.default code) ++ selected) state :=
  held.select trivial

/-- An object field read keeps `ScalarJoinsFact` with no known layouts and no selected arm, where
`unshaped` and `unselected` hold of every local (`ObjectsTagged.write_projection`). -/
example {owned : List FVarId} {frame : List CertiLean.Runtime.Value}
    {source : CertiLean.Runtime.State} {written : FVarId} {index : Nat}
    {object result : CertiLean.Runtime.Value}
    (held : ScalarJoinsFact directContext primitives frame owned (fun _ => none) [] source)
    (fresh : ∀ other ∈ owned, other.name ≠ written.name)
    (projection : CertiLean.Runtime.ObjectProjection index object source source result) :
    ScalarJoinsFact directContext primitives frame owned (fun _ => none) []
      (source.write written result) :=
  held.write fresh (fun _ _ known => by cases known) (fun _ member => by cases member)
    (held.tagged.write_projection projection)

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- A `UInt8` field read `let y := sproj[2, 0] x` to a local of that type, with no owned local,
no layouts and no selected arm, before a body that is no `let` and passes `checkCoveredJoinsWith`
at `resetCalls = false`, passes `checkScalarJoins`: an instance of the check that
`checkScalarJoinsOn_sound` assumes, at `resetCalls = false` and no field layouts. -/
example {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {budget fuel : Nat} {shaped : List FVarId} {x : FVarId} {declaration : LetDecl .impure}
    {next : Code .impure} (valueShape : declaration.value = .sproj 2 0 x)
    (typed : declaration.type = ScalarFieldType.uint8.supported.expr)
    (lookup : context.localType declaration.fvarId = some declaration.type)
    (nextShape : ∀ nextDeclaration nextCode, next ≠ .let nextDeclaration nextCode)
    (nextChecked :
      checkCoveredJoinsWith context call false budget shaped (fun _ => none) [] [] fuel next =
        true) :
    checkScalarJoins context call budget shaped (fun _ => none) [] [] fuel
      (.let declaration next) = true := by
  have uint8 : SupportedType.ofExpr? ScalarFieldType.uint8.supported.expr = some .uint8 :=
    SupportedType.ofExpr?_eq_some_iff.mpr rfl
  have found : scalarFieldTypeOf? declaration.type = some .uint8 := by
    simp [scalarFieldTypeOf?, typed, uint8]
  have nextCovered :
      checkCoveredJoinsOnAt false context call false true budget shaped (fun _ => none)
        (fun _ => none) [] [] fuel next = true := by
    cases next with
    | «let» nextDeclaration nextCode => exact absurd rfl (nextShape nextDeclaration nextCode)
    | _ => exact nextChecked
  have nextScalar :
      checkScalarJoinsOnAt false context call false budget shaped (fun _ => none)
        (fun _ => none) [] [] fuel next = true := by
    cases next with
    | «let» nextDeclaration nextCode => exact absurd rfl (nextShape nextDeclaration nextCode)
    | inc =>
        simp only [checkScalarJoinsOnAt, Bool.false_and, Bool.or_false]
        exact nextCovered
    | _ => simpa only [checkScalarJoinsOnAt] using nextCovered
  have scalarChecked : scalarLocal context declaration.fvarId = true := by
    simp [scalarLocal, lookup, typed, Direct.isObjectType, uint8]
  simp [checkScalarJoins, checkScalarJoinsWith, checkScalarJoinsOn, checkScalarJoinsOnAt,
    valueShape, found, scalarChecked, nextScalar, UInt32.size]

end ByteComparisons

end ScalarJoins

end CertiLeanTest.Heap.CountedScalarProj
