/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Heap.FieldOf
import CertiLean.Simulation.Concrete.Heap.Module.Claim
import CertiLean.Source.ClaimExternal
import CertiLean.Simulation.Concrete.Heap.Covered.LeafCheck
import CertiLeanTest.Heap.FieldOfCovered
import CertiLean.Tactic.Axioms
import CertiLean.Simulation.Concrete.Data.ScalarSet
import CertiLean.Simulation.Concrete.Heap.DeleteGuard

section

/-!
# `fieldOf` on a placed pair as a claim at Lean's spec

* `fieldOf_closedCall`: the closed call of `fieldOf` on the placed pair `(m, n)` returns
  `.scalar (.uint32 m)`, the value of `EndToEnd.FieldOf.fieldOf (m, n)`.
* `pairInputs`: the pairs placed by `pairArguments`, as `CountedSignature.PlacedInputs` of the
  signature of `fieldOf`.
* `fieldOf_returnsCorrectly`: the generated C function of `fieldOf` returns
  `scalarValue (.uint32 (EndToEnd.FieldOf.fieldOf p))` from every placed pair `p`
  (`CountedModule.returnsCorrectly_of_imageArguments`), the existential form;
* `fieldOfClosed`: the C functions of `fieldOf`, `field`, `lean_ctor_get`, `lean_unbox_uint32` and
  the header functions they call are closed under calls into themselves, with no external call
  (`externalCallsClosed_of_names`);
* `fieldOf_totalCorrect`: total correctness of `fieldOf` at its Lean definition in every runtime
  interface, by `totalCorrect_of_externalCallsClosed_values`; partial correctness is
  `(fieldOf_totalCorrect runtime).partialCorrect`.
-/

namespace CertiLeanTest.Heap.FieldOf

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd.FieldOf
open CertiLean.Source.Claim
open CertiLean.EndToEnd (scalarValue)

noncomputable section

/-- **The closed call of `fieldOf` on a placed pair.** For every pair `(m, n)` of `UInt32`, the
closed call (`Source.closedCall` over `Runtime.model basePrimitives`) of `fieldOf` on the reference
to the pair placed by `pairArguments m n` returns `.scalar (.uint32 (fieldOf (m, n)))`: the call of
`field` projects the first field `lean_box(m)` and unboxes it. -/
theorem fieldOf_closedCall (m n : UInt32) :
    ∃ finalState,
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave `CertiLean.EndToEnd.FieldOf.fieldOf
        (pairArguments m n).sources (pairArguments m n).image.source finalState
        (.scalar (.uint32 (CertiLean.EndToEnd.FieldOf.fieldOf (m, n)))) := by
  have unboxed : (m.toNat.toUInt32 : UInt32) = CertiLean.EndToEnd.FieldOf.fieldOf (m, n) :=
    UInt32.ofNat_toNat
  rw [← unboxed]
  exact ⟨_, CertiLean.Source.closedCall_body (d := fieldOfDeclaration) (.tail _ (.head _))
    fieldOfValue_eq rfl
    (.letStep (.fullApply (.cons (.fvar rfl) .nil)
      (CertiLean.Source.closedCall_body (d := fieldDeclaration) (.head _) fieldValue_eq rfl
        (.letStep (.objectProjection rfl (.constructor rfl rfl rfl))
          (.letStep (.unbox rfl .uint32) (.return rfl)))))
      (.return rfl))⟩

/-- The pairs `(m, n)` placed by `pairArguments m n`, as placed inputs of the signature of
`fieldOf`: the reference has the parameter type, the floors are 0, and the pointer is cast to the
parameter type in every memory. -/
def pairInputs (runtime : Concrete.Runtime.Interface) :
    (fieldOfSignature runtime).PlacedInputs (UInt32 × UInt32) where
  arguments pair := pairArguments pair.1 pair.2
  typed _ := pairArguments_typed
  meets _ := ParametersAtLeast.zero _ _ _
  casted pair initialMemory := pairArguments_casted runtime pair.1 pair.2 initialMemory

/-- **`fieldOf` at Lean's spec, `ReturnsCorrectly` (neither partial correctness nor total correctness).** For every
runtime interface and every headroom with `1 + headroom < 2 ^ 31`, every call of the generated C
function of `fieldOf` on a pair `p` placed by `pairArguments` in any memory, at a call
continuation (`pairInputs`), has a run that returns the `int` value of
`EndToEnd.FieldOf.fieldOf p` (`CountedModule.returnsCorrectly_of_imageArguments` with
`fieldOf_closedCall`). -/
theorem fieldOf_returnsCorrectly (runtime : Concrete.Runtime.Interface) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ReturnsCorrectly (clightRun checked runtime fieldOfLowered.function)
      (pairInputs runtime).inputs
      (clightOutputs checked runtime (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      CertiLean.EndToEnd.FieldOf.fieldOf :=
  (fieldOf_countedModule runtime).returnsCorrectly_of_imageArguments
    (signatures_fieldOf runtime) (pairInputs runtime) room .uint32 uint32Value_injective
    CertiLean.EndToEnd.FieldOf.fieldOf fun pair => fieldOf_closedCall pair.1 pair.2

/-- The source names of the internal C functions that a call of `fieldOf` runs: its own, the one of
`field`, `lean_ctor_get` and `lean_unbox_uint32` with the header functions they call. -/
noncomputable def fieldOfNames : List String :=
  [fieldOfFunction.definition.name, fieldFunction.definition.name, "lean_ctor_get",
    "lean_ctor_obj_cptr", "lean_to_ctor", "lean_unbox_uint32", "lean_unbox", "lean_ctor_get_uint32"]

/-- Each name of `fieldOfNames` defines an internal function whose body calls only the functions
of `fieldOfNames` and whose parameters and locals avoid their names, by `kernel_rfl` (a helper for
`fieldOfClosed`, no compilation claim). -/
theorem fieldOfNames_check : namesClosedCheck checked [] fieldOfNames = true := by
  kernel_rfl

/-- The functions named by `fieldOfNames` are closed under calls into themselves in
`clightModel checked runtime` with the Clight1 entry, with no external call, by
`externalCallsClosed_of_names` with `fieldOfNames_check`: the `ExternalCallsClosed` premise of
total correctness. -/
theorem fieldOfClosed (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (NamedFunctions checked fieldOfNames) (fun _ => False)
      (namedCallee checked ([] ++ fieldOfNames)) :=
  externalCallsClosed_of_names programCertificate.definitionNamesNodup fieldOfNames_check
    fun _ member => (List.not_mem_nil member).elim

/-- **Total correctness of `fieldOf` at Lean's spec.** For every runtime interface, every execution of the
generated C function of `fieldOf`, from a call on a pair `p` placed by `pairArguments` in any
memory at a call continuation (`pairInputs`), ends, and every outcome at which it ends is the
`int` value of `EndToEnd.FieldOf.fieldOf p`, by `totalCorrect_of_externalCallsClosed_values` with
`fieldOfClosed` and `fieldOf_returnsCorrectly` at headroom 0. Partial correctness is its `partialCorrect`. -/
theorem fieldOf_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem checked runtime fieldOfLowered.function)
      ((pairInputs runtime).inputs.atCalls fun _ _ represented => ⟨represented.1, trivial⟩)
      (clightOutputs checked runtime (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      CertiLean.EndToEnd.FieldOf.fieldOf :=
  totalCorrect_of_externalCallsClosed_values (I := (pairInputs runtime).inputs)
    (fieldOfClosed runtime) (fun outside => outside.elim)
    ⟨fieldOfFunction.definition.name, List.mem_cons_self .., by kernel_rfl⟩
    (fun _ _ represented => ⟨represented.1, trivial⟩) (fun _ _ _ represented => represented)
    (fieldOf_returnsCorrectly runtime (headroom := 0) (by decide))

end

end CertiLeanTest.Heap.FieldOf

end

section

/-!
# A projection `let` in a body with big-number leaves: `EndToEnd.FieldOf` at `field`

The body of `field` (`Heap/FieldOfCovered.lean`), `let fst.2 := oproj[0] p.1; let _x.3 := unbox
fst.2; return _x.3`, as a `CoveredLeafReady` body whose first node is the constructor
`CoveredLeafReady.projection` and whose rest is a covered run (`CoveredLeafReady.covered`), at no
owned parameter, for every runtime, caller frame, room, list of declarations, function map and
further entry premise `extra`. The premises of the constructor hold at the recorded module: the
emitted program and its composites (`emittedProgram`, `checked_composites`), the emitted function
names of the generated function of `field` (`JoinedCallee.functionNames`) and the Nat literal
target compatibility of its context (`programNatLiteralTargetCompatibilityAtDeclaration`).
`field_checkedLeafReady`: the same body passes `checkLeafBodyAt true` with one `let` in front, so
it is `CoveredLeafReady` by `checkLeafBodyAt_sound`, whose premise `projectionFacts` holds at the
recorded module, at the runtime with the reference-count rules and every base whose extension has
the constructor and scalar-store rules. This is one example; the constructor, the check and their
soundness (`CoveredLeafReady.leafRecursiveWith`, `CoveredLeafReady.returnsAt`,
`checkLeafBodyAt_sound`) hold for every program.
-/

namespace CertiLeanTest.Heap.FieldOfLeaf

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.FieldOf
open CertiLeanTest.Heap.FieldOf
open CertiLeanTest.Heap.FieldOfCovered

/-- The body of `field` is `CoveredLeafReady` at no owned parameter, for every runtime, caller
frame, room, list of declarations `P`, function map and premise `extra`: the projection of the
borrowed `p.1` is `CoveredLeafReady.projection`, and the `UInt32` unbox and the return of `_x.3`
are a covered run. -/
theorem field_coveredLeafReady (runtime : Concrete.Runtime.Interface)
    (frame : List CertiLean.Runtime.Value) (headroom : Nat) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    CoveredLeafReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee runtime).directContext (fieldCallee runtime).declaration.type
      (fieldCallee runtime).lowered.function (coveredSignatures runtime) frame headroom P
      functions extra (headroom + 0) [] (fieldCallee runtime).code :=
  .projection rfl emittedProgram checked_composites (fieldCallee runtime).functionNames
    (programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl) rfl rfl
    (fun _ member => nomatch member)
    (.covered
      (.unbox rfl emittedProgram prims_withPartialApply_boxingRefinement rfl rfl
        (fun _ member => nomatch member)
        (scalarLocal_sound (show scalarLocal fieldContext unboxLet.fvarId = true by kernel_rfl))
        (.return (uniqFVarId 3)
          (fieldCallee runtime).returnTypesReady.letDecl_next.letDecl_next.returned
          (Nat.le_refl _) (List.Mem.head _))))

/-- The body of `field` passes `checkLeafBodyAt true` at no owned local with one `let` in front
(evaluated by the kernel), so it is `CoveredLeafReady` from every final headroom to itself, for
every base runtime whose extension has the constructor and scalar-store rules, caller frame, list
of declarations `P`, function map and premise `extra`: `checkLeafBodyAt_sound` at the extern check
that accepts nothing, the covered check of `checkCoveredBody_sound` at the inline header, and the
projection facts of the recorded module. -/
theorem field_checkedLeafReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    CoveredLeafReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom P functions extra
      finalHeadroom [] (fieldCallee (RefCountRuntimeLayer.extend base)).code := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact checkLeafBodyAt_sound (budget := 0) LeafExternsChecked.none
    (fun ready accepted =>
      checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
        ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
        ⟨rfl, emittedProgram, checked_composites,
          ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
          CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
            CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
        ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
          CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build
            _ _ _ CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
        ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
          ⟨ScalarSetters.ofInlineBuild
            CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩,
          rfl⟩
        CoveredCallsChecked.none finalHeadroom ready accepted)
    (Nat.zero_le _)
    (fun _ => ⟨rfl, emittedProgram, checked_composites,
      ⟨(fieldCallee (RefCountRuntimeLayer.extend base)).functionNames⟩,
      programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl⟩)
    (fieldCallee (RefCountRuntimeLayer.extend base)).returnTypesReady
    (show checkLeafBodyAt true fieldContext (fun _ _ => none) (fun _ _ => none) 3 0 1 [] fieldCode
      = true by kernel_rfl)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms field_coveredLeafReady field_checkedLeafReady

end CertiLeanTest.Heap.FieldOfLeaf

end

section

/-!
# The front chain of scalar setters

`ScalarSetChain.strip target code` (`Data/ScalarSet.lean`) reduces by `rfl` on concrete code: it
removes the setters on `target` whose conditions hold and stops at the first other statement,
at a setter on another local, and at a setter whose offset or index does not fit in 32 bits.
`ScalarSetChain.strip_chain` turns each result into a `ScalarSetChain`.
-/

namespace CertiLeanTest.Heap.ScalarSet

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A setter on another local ends the chain. -/
example :
    ScalarSetChain.strip ⟨`x⟩
        (.uset ⟨`x⟩ 1 ⟨`y⟩ (.uset ⟨`z⟩ 1 ⟨`y⟩ (.return ⟨`y⟩))) =
      .uset ⟨`z⟩ 1 ⟨`y⟩ (.return ⟨`y⟩) := by
  rfl

/-- A `uset` index that does not fit in 32 bits ends the chain. -/
example :
    ScalarSetChain.strip ⟨`x⟩
        (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ UInt32.size ⟨`y⟩ (.return ⟨`x⟩))) =
      .uset ⟨`x⟩ UInt32.size ⟨`y⟩ (.return ⟨`x⟩) := by
  rfl

/-- The whole run of setters on `x` before the `return` is a chain. -/
example :
    ScalarSetChain ⟨`x⟩ (.return ⟨`x⟩)
      (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ 1 ⟨`y⟩ (.return ⟨`x⟩))) :=
  ScalarSetChain.strip_chain ⟨`x⟩ (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ 1 ⟨`y⟩ (.return ⟨`x⟩)))

end CertiLeanTest.Heap.ScalarSet

end

section

/-!
# Instances of the guarded setters

* `setsGuarded_resetReuse`: the shape of Lean's expansion of reset and reuse,
  `jp j y d := let z := f; cases d | 0 => setTag y 1; return y | 1 => return z;
  let c := isShared x; cases c | 0 => goto j x c | 1 => dec x; goto j ◾ c`, passes the check with
  no fact at its start: the contract of `j` is the `flag` of `d` at `y`, which both jumps
  establish, and the call `f` between the start of the body and its `cases` keeps it.
* `setsGuarded_resetShared`: the same with `goto j x c` in the arm of the byte `1` passes too (the
  byte `1` selects the arm of the body without the setter).
* `setsGuarded_constructor`: `let x := ctor; sset x[0, 0] : UInt8 := y; return x` passes with or
  without calls: the setter acts on the fresh object.
* `setsGuarded_stepsResetReuse`: the expansion of reset and reuse does not pass at
  `calls = false`: the call `f` in the body of `j` drops the `flag` fact.
* `setsGuarded_bare`, `setsGuarded_sharedArm` and `setsGuarded_unchecked`: a setter on a
  parameter, the setter in the arm of the byte `1`, and a jump to the join point with no `isShared`
  check do not pass.
* `reuseState_all` and `reuseState_select`: at a state where `x` reads a counted object of count
  `1` and `c` the byte `0`, the fact `flag c x` holds and the byte `0` selects the setter arm, at
  whose facts `x` is counted (`SetGuard.All.select`, `SetGuard.All.counted`).
* `reuseState_afterLet` and `reuseState_afterStep`: a `let` under primitives whose steps keep the
  state keeps that fact, by `Primitives.KeepsCounted` for every value and by
  `Primitives.KeepsCountedSteps` for a value that is neither a call nor a closure application.
* `reuseState_arm` and `reuseState_jumped`: the setter arm and the body of `j` after the jump are
  `GuardedAt` points.
-/

namespace CertiLeanTest.Heap.SetGuard

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

/-- The arms `| 0 => zero | 1 => one` of a `cases` on a byte. -/
def flagAlternatives (zero one : Code .impure) : List (Alt .impure) :=
  [.ctorAlt { name := `Bool, cidx := 0, size := 0, usize := 0, ssize := 0 } zero,
    .ctorAlt { name := `Bool, cidx := 1, size := 0, usize := 0, ssize := 0 } one]

/-- `cases c of | 0 => zero | 1 => one`, for the byte `c` of index `check`. -/
def byteCases (check : Nat) (zero one : Code .impure) : Code .impure :=
  .cases (.mk ``Bool (.const `obj []) (uniqFVarId check) (flagAlternatives zero one).toArray)

/-- `let c := isShared x; cases c of | 0 => zero | 1 => one`. -/
def flagSwitch (zero one : Code .impure) : Code .impure :=
  .let (.mk (uniqFVarId 2) `c (.const `UInt8 []) (.isShared (uniqFVarId 1))) (byteCases 2 zero one)

/-- `setTag x 1; return x`. -/
def tagged : Code .impure := .setTag (uniqFVarId 1) 1 (.return (uniqFVarId 1))

/-- A parameter of index `index`. -/
def param (index : Nat) : Param .impure :=
  { fvarId := uniqFVarId index, binderName := `p, type := .const `obj [], borrow := false }

/-- `jp j y d := let z := f; cases d | 0 => setTag y 1; return y | 1 => return z`. -/
def resetJoin : FunDecl .impure :=
  .mk (uniqFVarId 3) `j #[param 4, param 5] (.const `obj [])
    (.let (.mk (uniqFVarId 6) `z (.const `obj []) (.fap `f #[]))
      (byteCases 5 (.setTag (uniqFVarId 4) 1 (.return (uniqFVarId 4))) (.return (uniqFVarId 6))))

/-- `goto j object c`. -/
def jump (object : Arg .impure) : Code .impure := .jmp (uniqFVarId 3) #[object, .fvar (uniqFVarId 2)]

/-- `resetJoin`, then `let c := isShared x; cases c | 0 => goto j x c | 1 => dec x; goto j shared c`. -/
def resetReuse (shared : Arg .impure) : Code .impure :=
  .jp resetJoin
    (flagSwitch (jump (.fvar (uniqFVarId 1))) (.dec (uniqFVarId 1) 1 true false none (jump shared)))

theorem setsGuarded_resetReuse : setsGuarded true [] [] (resetReuse .erased) = true := by decide

theorem setsGuarded_resetShared :
    setsGuarded true [] [] (resetReuse (.fvar (uniqFVarId 1))) = true := by decide

theorem setsGuarded_stepsResetReuse : setsGuarded false [] [] (resetReuse .erased) = false := by
  decide

theorem setsGuarded_unchecked :
    setsGuarded true [] [] (.jp resetJoin (jump (.fvar (uniqFVarId 1)))) = false := by decide

theorem setsGuarded_constructor (calls : Bool) :
    setsGuarded calls [] []
      (.let (.mk (uniqFVarId 3) `x (.const `obj [])
          (.ctor { name := `B, cidx := 0, size := 0, usize := 0, ssize := 1 } #[]))
        (.sset (uniqFVarId 3) 0 0 (uniqFVarId 4) (.const `UInt8 []) (.return (uniqFVarId 3)))) =
      true := by cases calls <;> decide

/-- Join the reused and fresh paths just before a store. The second parameter can alias
the first, but a fact about the second argument alone cannot justify the store. -/
def storeJoin (shared : Code .impure) : Code .impure :=
  .jp (.mk (uniqFVarId 3) `store #[param 4, param 5] (.const `obj [])
    (.setTag (uniqFVarId 4) 1 (.return (uniqFVarId 4))))
    (flagSwitch (storeJump 1 1) shared)
where
  storeJump (x y : Nat) : Code .impure :=
    .jmp (uniqFVarId 3) #[.fvar (uniqFVarId x), .fvar (uniqFVarId y)]

/-- The shared path allocates a fresh object in local 6. -/
def withFresh (next : Code .impure) : Code .impure :=
  .let (.mk (uniqFVarId 6) `fresh (.const `obj [])
    (.ctor { name := `B, cidx := 0, size := 0, usize := 0, ssize := 0 } #[])) next

theorem setsGuarded_storeJoin :
    setsGuarded true [] [] (storeJoin (withFresh (storeJoin.storeJump 6 1))) = true := by decide

theorem setsGuarded_wrongArgument :
    setsGuarded true [] [] (storeJoin (withFresh (storeJoin.storeJump 1 6))) = false := by decide

theorem setsGuarded_duplicateParam :
    setsGuarded true [] [] (.jp (.mk (uniqFVarId 3) `j #[param 1, param 1] (.const `obj []) tagged)
      (withFresh (storeJoin.storeJump 6 2))) = false := by decide

/-- The outer join never sets its first parameter directly. Its flag must still reach
the zero arm, where the object is forwarded to the store in the inner join. -/
def forwardedStore : FunDecl .impure :=
  .mk (uniqFVarId 3) `outer #[param 4, param 5] (.const `obj [])
    (.jp (.mk (uniqFVarId 7) `inner #[param 8] (.const `obj [])
      (.setTag (uniqFVarId 8) 1 (.return (uniqFVarId 8))))
      (byteCases 5 (send 4) (withFresh (send 6))))
where
  send (n : Nat) : Code .impure := .jmp (uniqFVarId 7) #[.fvar (uniqFVarId n)]

theorem setsGuarded_forwardedStore :
    setsGuarded true [] [] (.jp forwardedStore
      (flagSwitch (jump (.fvar (uniqFVarId 1))) (jump .erased))) = true := by decide

theorem setsGuarded_forwardedUnchecked :
    setsGuarded true [] [] (.jp forwardedStore (jump (.fvar (uniqFVarId 1)))) = false := by decide

/-- A nested join writes the first outer parameter, captured without a further argument. -/
private def capturedStore (shared : Nat) : Code .impure :=
  .jp (.mk (uniqFVarId 3) `store #[param 4, param 5] (.const `obj [])
    (.jp (.mk (uniqFVarId 7) `inner #[param 8] (.const `obj [])
      (.setTag (uniqFVarId 4) 1 (.return (uniqFVarId 4))))
      (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 5)])))
    (flagSwitch (storeJoin.storeJump 1 1) (withFresh (storeJoin.storeJump shared 1)))

/-- Both paths supply a counted object to the captured setter. -/
example : setsGuarded true [] [] (capturedStore 6) = true := by decide

/-- Forwarding the unchecked object instead of the allocation still fails. -/
example : setsGuarded true [] [] (capturedStore 1) = false := by decide

#assert_axioms SetGuard.All.jump setsGuarded_storeJoin setsGuarded_wrongArgument
  setsGuarded_duplicateParam setsGuarded_forwardedStore setsGuarded_forwardedUnchecked

theorem setsGuarded_bare : setsGuarded true [] [] tagged = false := by decide

theorem setsGuarded_sharedArm :
    setsGuarded true [] [] (flagSwitch (.return (uniqFVarId 1)) tagged) = false := by decide

/-- A counted constructor object of count `1` with no field. -/
def exclusive : HeapObject :=
  { header := { references := .singleThreaded 1, tag := 0, other := 0 },
    payload := .constructor [] [] [] }

/-- `x` reads the address `0` of `exclusive`, and `c` reads the byte `0`. -/
def reuseState : State :=
  { locals := fun fvarId =>
      match fvarId.name with
      | .num _ 1 => some (.heap 0)
      | .num _ 2 => some (.scalar (.uint8 0))
      | _ => none,
    heap := fun address => if address = 0 then some exclusive else none,
    next := 1 }

theorem reuseState_all : SetGuard.All [.flag (uniqFVarId 2) (uniqFVarId 1)] reuseState := by
  intro guard member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨0, rfl, fun _ address read found lookup => ?_⟩
  change some (Value.heap 0) = some (.heap address) at read
  cases read
  simp only [reuseState, ite_true, Option.some.injEq] at lookup
  subst lookup
  simp [exclusive]

theorem reuseState_select : reuseState.CountedAt (uniqFVarId 1) := by
  obtain ⟨alternative, member, code, arm⟩ :=
    SetGuard.All.select (discriminant := uniqFVarId 2)
      (alternatives := flagAlternatives tagged (.return (uniqFVarId 1)))
      reuseState_all rfl rfl rfl
  have checked :
      setsGuardedAltList true [] [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 2)
        (flagAlternatives tagged (.return (uniqFVarId 1))) = true := by decide
  have passes := setsGuardedAltList_mem checked member
  simp only [flagAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact arm.counted (Bool.and_eq_true_iff.mp passes).1
  · simp [Alt.getCode, tagged] at code

/-- Primitives whose every step keeps the state. -/
def frozen : Primitives where
  byteOrder := .little
  literal := fun _ state later _ => later = state
  call := fun _ _ state later _ => later = state
  partialApply := fun _ _ state later _ => later = state
  applyClosure := fun _ _ state later _ => later = state
  reset := fun _ _ state later _ => later = state
  reuse := fun _ _ _ _ state later _ => later = state
  box := fun _ _ state later _ => later = state
  unbox := fun _ _ state later _ => later = state
  decrement := fun _ _ _ _ _ state later => later = state
  delete := fun _ state later => later = state

theorem frozen_keepsCounted : frozen.KeepsCounted where
  literal := by rintro _ _ _ _ rfl; exact State.KeepsCounted.refl _
  call := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  partialApply := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  applyClosure := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  reset := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  reuse := by rintro _ _ _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  box := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  unbox := by rintro _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  decrement := by rintro _ _ _ _ _ _ _ rfl; exact State.KeepsCounted.refl _
  delete := by rintro _ _ _ rfl; exact State.KeepsCounted.refl _

/-- Every `let` of a fresh variable under `frozen` keeps the flag of `reuseState`. -/
theorem reuseState_afterLet {type : Expr} {value : LetValue .impure} {evaluated : State}
    {result : Value} (evaluation : EvalLet (model frozen) reuseState type value evaluated result) :
    SetGuard.All (SetGuard.afterLet [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 7))
      (evaluated.write (uniqFVarId 7) result) :=
  reuseState_all.afterLet (EvalLet.keepsCounted frozen_keepsCounted evaluation)

/-- Every `let` of a fresh variable under `frozen` whose value is neither a call nor a closure
application keeps the flag of `reuseState` by the steps alone (`calls = false`). -/
theorem reuseState_afterStep {type : Expr} {value : LetValue .impure} {evaluated : State}
    {result : Value} (plain : SetGuard.isCall value = false)
    (evaluation : EvalLet (model frozen) reuseState type value evaluated result) :
    SetGuard.All (SetGuard.afterLet [.flag (uniqFVarId 2) (uniqFVarId 1)] (uniqFVarId 7))
      (evaluated.write (uniqFVarId 7) result) :=
  reuseState_all.afterLet
    (EvalLet.keepsCountedAt (calls := false) frozen_keepsCounted.toKeepsCountedSteps (.inr plain)
      evaluation)

/-- The jump `jmp j x c` from `reuseState` binds `y` and `d` of `resetJoin` where `flag d y`, the
fact of its contract, holds. -/
theorem reuseState_jump :
    SetGuard.All (JoinContract.of [] resetJoin).entry
      ((reuseState.write (uniqFVarId 4) (.heap 0)).write (uniqFVarId 5) (.scalar (.uint8 0))) :=
  SetGuard.All.jump (primitives := frozen)
    (arguments := [.fvar (uniqFVarId 1), .fvar (uniqFVarId 2)])
    reuseState_all (by decide) (by decide) (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl

/-- The arm `0` of `cases c` at `reuseState` is a `GuardedAt` point, with or without calls. -/
theorem reuseState_arm (calls : Bool) : GuardedAt calls JoinEnv.empty reuseState tagged :=
  GuardedAt.cases (body := tagged)
    (guarded := ⟨[], [.flag (uniqFVarId 2) (uniqFVarId 1)], trivial, by cases calls <;> decide,
      reuseState_all⟩)
    (cases := .mk ``Bool (.const `obj []) (uniqFVarId 2)
      (flagAlternatives tagged (.return (uniqFVarId 1))).toArray)
    rfl rfl rfl

/-- The jump `goto j x c` from `reuseState` starts the body of `resetJoin` at a `GuardedAt`
point. -/
theorem reuseState_jumped :
    GuardedAt true (JoinEnv.empty.insert resetJoin)
      ((reuseState.write (uniqFVarId 4) (.heap 0)).write (uniqFVarId 5) (.scalar (.uint8 0)))
      resetJoin.value :=
  GuardedAt.jump (primitives := frozen) (target := uniqFVarId 3) (declaration := resetJoin)
    (arguments := #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 2)])
    ⟨[JoinContract.of [] resetJoin], [.flag (uniqFVarId 2) (uniqFVarId 1)],
      ⟨⟨resetJoin, [], rfl, rfl, by decide⟩, trivial⟩, by decide, reuseState_all⟩
    rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl

/-- The inner join forwards control to a deletion in the outer join. A parameter
shadowing the captured local must invalidate the fact about that local. -/
def nestedDelete (index : Nat) : Code .impure :=
  .jp (.mk (uniqFVarId 3) `outer #[] (.const `obj [])
    (.del (uniqFVarId 1) (.return (uniqFVarId 2))))
    (.jp (.mk (uniqFVarId 4) `inner #[param index] (.const `obj [])
      (.jmp (uniqFVarId 3) #[])) (.jmp (uniqFVarId 4) #[.fvar (uniqFVarId 2)]))

theorem nestedDelete_checked :
    deletesLive [] [.counted (uniqFVarId 1)] [uniqFVarId 1] (nestedDelete 5) = true := by decide

theorem nestedDelete_shadowed :
    deletesLive [] [.counted (uniqFVarId 1)] [uniqFVarId 1] (nestedDelete 1) = false := by decide

theorem nestedDelete_uncounted :
    deletesLive [] [] [uniqFVarId 1] (nestedDelete 5) = false := by decide

#assert_axioms DeleteContract.inScope_hold DeleteContract.ready_hold nestedDelete_checked
  nestedDelete_shadowed nestedDelete_uncounted

end CertiLeanTest.Heap.SetGuard

end
