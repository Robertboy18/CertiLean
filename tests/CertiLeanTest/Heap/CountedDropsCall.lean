/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigResults
import CertiLean.Runtime.Contract.BigSizeToInt
import CertiLeanTest.Heap.CountedRelease

/-!
# Checked drops of a body that calls

Instances of the premises of `MpzGhost.Framed.countedDropsCallRun` and
`MpzGhost.Framed.countedDropsBodiesRefineOn`:

* `callDropBody`, `let y := f x; dec x 1 true false none; return y`: its `let` destination `y` is
  neither dropped nor passed to a call (`callDropBody_fresh`), its dropped locals are `[x]`
  (`countedDecIds`), and the call of `f` is no call of a declaration of the empty module, so the
  locals of its calls of that module are `[]` (`countedCallIds`);
* `fieldsCell_bigValues`: the arguments `[x]` of the call evaluate, in the state of
  `fieldsCell_write_dropsBig`, to the big number at address 1, so its values are
  `State.BigValues` (`State.DropsBig.evalArgs`);
* `allocate_bigValues`: the least big natural at address 2 of the allocation after the objects
  of `fieldsCell` and the small natural 3 are `State.BigValues` there (`State.BigValues.of_reps`);
* `emptyModule_callsRefineOn`: the closed calls of the empty module refine from the calls of
  `countedBigArguments []` at the headed ghost of `MpzGhost.ofExtent`
  (`MpzGhost.Framed.countedDropsCallsRefineOn`).
* `return_liftDrops`: the body `return x`, certified with no checked decrement, is certified at
  `drops = true` (`CalleeBodyReadyWith.liftDrops`).
* `dropReturn_checkAtWith`: the body validator at `drops = true` takes `dec x 1 true false none;
  return y` and certifies it by `BodyReadyWith.checkedDec` (`BodyModule.checkAtWith_sound`).

They are examples; the theorems they instantiate hold for every program.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLeanTest.Heap.CountedRelease

namespace CertiLeanTest.Heap.CountedDropsCall

/-- `let y := f x`. -/
def callDeclaration : LetDecl .impure :=
  { fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
    value := .fap `f #[.fvar ⟨`x⟩] }

/-- `let y := f x; dec x 1 true false none; return y`. -/
def callDropBody : Code .impure :=
  .let callDeclaration (.dec ⟨`x⟩ 1 true false none (.return ⟨`y⟩))

/-- The dropped locals of `callDropBody` are `[x]`; its call of `f` is no call of a declaration of
the empty module, so the locals of its calls of that module are `[]`. -/
theorem callDropBody_ids :
    countedDecIds callDropBody = [⟨`x⟩] ∧ countedCallIds [] callDropBody = [] :=
  ⟨rfl, rfl⟩

/-- The `let` destination `y` of `callDropBody` is neither dropped nor passed to a call, so its
`let` is a `BigLet` (`BigLet.of_fresh`, the premise `bigLets` of
`MpzGhost.Framed.countedDropsCallRun`). -/
theorem callDropBody_fresh :
    ∀ declaration ∈ ContractLine.countedLets callDropBody,
      ∀ objectId ∈ countedDecIds callDropBody ++ countedCallIds [] callDropBody,
        objectId.name ≠ declaration.fvarId.name := by
  decide

/-- The arguments `[x]` of the call of `callDropBody` evaluate, in the state of
`fieldsCell_write_dropsBig`, to the big number at address 1, a `State.BigValues` list
(`State.DropsBig.evalArgs`): the premise `big` of `MpzGhost.Framed.countedDropsCallRun` holds
for these values (`State.BigParams.of_all`). -/
theorem fieldsCell_bigValues :
    ((fieldsCell.write ⟨`x⟩ (.heap 1)).allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz 7 }).1.BigValues [.heap 1] :=
  fieldsCell_write_dropsBig.evalArgs (primitives := CertiLean.Source.Model.prims)
    (arguments := [.fvar ⟨`x⟩])
    (fun _ member => by
      cases List.mem_singleton.mp member
      exact List.mem_singleton.2 rfl)
    (.cons (.fvar rfl) .nil)

/-- The least big natural `Source.Model.bound` at address 2, allocated after the objects of
`fieldsCell`, and the small natural 3 are `State.BigValues` in that state
(`State.BigValues.of_reps`): the state is below its frontier (`State.allocate_heapBelowNext`), the
object at address 2 represents the big natural and the immediate 3 the small one. -/
theorem allocate_bigValues :
    (fieldsCell.allocate
        { header := { references := .singleThreaded 1, tag := 0, other := 0 }
          payload := .mpz (Int.ofNat CertiLean.Source.Model.bound) }).1.BigValues
      [.heap 2, .tagged 3] :=
  CertiLean.Runtime.State.BigValues.of_reps
    (fieldsCell.allocate_heapBelowNext _ fieldsCell_heapBelowNext)
    (fun _ member => by
      rcases List.mem_cons.1 member with rfl | member
      · exact .inl ⟨_, .inr ⟨Nat.le_refl _, 2, _, rfl, rfl, rfl⟩⟩
      · cases List.mem_singleton.1 member
        exact .inl ⟨3, CertiLean.Source.Model.NatRep.small (by decide)⟩)

/-- The closed calls of the empty module refine under the counts and the tie of the headed ghost
of `MpzGhost.ofExtent` from the calls of `countedBigArguments []`
(`MpzGhost.Framed.countedDropsCallsRefineOn` at `MpzGhost.ofExtent_framed`, at `drops = true`):
its premises hold at the empty module and the empty function map. -/
theorem emptyModule_callsRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program) :
    CallsRefineOn (countedBigArguments [])
      (WithCounts 0 (MpzTied MpzGhost.ofExtent.headed entry)) program runtime projectionIds []
      (fun _ => none) (CertiLean.Source.Model.prims.closeCalls []).call :=
  MpzGhost.ofExtent_framed.countedDropsCallsRefineOn (P := []) (functions := fun _ => none)
    (drops := true) (checked := []) (excluded := []) (names := []) checkedProgramInput (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (fun _ member => nomatch member)
    (fun _ member => nomatch member) (countedBigArguments_dropsPre [])
    (fun _ member => nomatch member)

/-- The body `return x` certified at `drops = false` (`BodyReadyWith.return`) is certified
at `drops = true` (`CalleeBodyReadyWith.liftDrops`), at every program and module. -/
theorem return_liftDrops
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} (x : FVarId) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      true [] [] false true (.return x) :=
  CalleeBodyReadyWith.liftDrops (.return x)

/-- The body validator at `drops = true` takes the nonpersistent checked decrement of
`dec x 1 true false none; return y` (witness `.rc .leaf`) at every profile with the release
facts and the decrement steps, and `BodyModule.checkAtWith_sound` certifies the body by
`BodyReadyWith.checkedDec`, at every program and module. -/
theorem dropReturn_checkAtWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (x y : FVarId)
    (release : profile.release.isSome) (decrement : profile.decrement.isSome) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      true module.statics module.cells false true (.dec x 1 true false none (.return y)) :=
  BodyModule.checkAtWith_sound (profile := profile) (.rc .leaf) _
    (fun _ member => by simp [BodyWitness.holes] at member)
    (by simp [BodyModule.checkAtWith, BodyModule.checkBody, release, decrement])

end CertiLeanTest.Heap.CountedDropsCall

#print axioms CertiLeanTest.Heap.CountedDropsCall.callDropBody_ids
#print axioms CertiLeanTest.Heap.CountedDropsCall.callDropBody_fresh
#print axioms CertiLeanTest.Heap.CountedDropsCall.fieldsCell_bigValues
#print axioms CertiLeanTest.Heap.CountedDropsCall.allocate_bigValues
#print axioms CertiLeanTest.Heap.CountedDropsCall.emptyModule_callsRefineOn
#print axioms CertiLeanTest.Heap.CountedDropsCall.return_liftDrops
#print axioms CertiLeanTest.Heap.CountedDropsCall.dropReturn_checkAtWith
