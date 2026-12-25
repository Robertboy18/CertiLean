/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Shaped
import CertiLeanExamples.GetOr0
import CertiLean.Simulation.Concrete.Body.Counted
import CertiLean.Tactic.Body.Callee
import CertiLeanTest.Body.Shaped

/-!
# The call of `getOr0` from a caller, with every premise discharged

`ShapedBodyReady.clightCallRun_of_arguments` gives the Clight call run (`ClightCallRun`) of a
generated function whose body is certified, from premises a caller establishes: argument values
of the generated parameter types, with the parameter shapes in the caller's heap, from a caller
state whose objects lie below `next`, and a source execution of the body. This file instantiates
every premise for the recorded `getOr0` (`CertiLeanExamples.GetOr0.Source`):

* the program `callProgram`: the program of the recorded C file checked against the replacement
  runtime header, with the inline-closure header the recording uses (`headerBuilt`);
* the runtime `callRuntime`: the data runtime layers over `EndToEnd.dispatcherBase`;
* the primitives `callPrimitives`: the top-half primitives with the closure partial
  applications of `GlobalInfo.empty`, and no calls (`noCalls`; the body calls nothing);
* the module `[getOr0.certified.input.declaration]` and no Clight functions for the callees;
* the callee: the `GeneratedCallee` that `Closing.Input.ObjectReady.generatedCallee` derives
  from `getOr0.certified.ready`, with the parameter type `parameterType` checked by the kernel;
* the body certificate: `Body.Shaped.getOr0Ready` (one kernel evaluation of the validator);
* the arguments: `none`, the scalar box `.tagged 0` in the empty heap, and `some 5`, the
  `Option.some` constructor object at address 0 of `(objectSource (some 5)).1` whose field is
  the box of `5`;
* the source executions `noneExecution` and `someExecution` of the body, returning `0` and `5`.

`noneCallRun` and `someCallRun` conclude `ClightCallRun` of `getOr0.certified.function`: for every
caller memory, world, frame and argument values related to the source arguments, the call takes
Clight steps back to the caller, with the result `UInt32` `0` (resp. `5`) and the caller's state
(the body allocates nothing).

`noneCountedCallRun` and `someCountedCallRun` instantiate every premise of
`lower_countedCallRun`, the counted call run of a `CountedBodyReady` body over a ready module, for
the same calls: the empty module (no `ReadyCallee` is needed), no Clight functions, the
primitives `Source.Model.prims`, the body certificate `CountedBodyReady.shaped getOr0Ready` at
every headroom and the floor `0`, the entry shapes from `HeapInvariant.bindParams_enter`, the
source executions `noneModuleExecution` and `someModuleExecution` in the model of the closed empty
module, and the final heaps: empty for `none`, the one `Option.some` constructor with count `1`
for `some 5`. They conclude `CountedClightCallRun`: `CountsReady` at every headroom at the call
gives `CountsReady` at `finalHeadroom` after the return (for `some 5`, when
`1 + finalHeadroom < 2 ^ 31`).

`recordedCallRefines` is the closing theorem of call-free bodies with object `cases`
(`Closing.Input.shapedCallRefines_of_validateShaped`) at the recorded input: the claim
`ShapedCallRefines` of `getOr0.certified.function` (compiler IR → C refinement) for every run of the recorded
body from typed `Option`-shaped arguments, in the model of the closed calls of the recorded
declaration, from one kernel evaluation of the shaped validator on the recorded body.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (HeapInvariant Shaped ParametersShaped)
open CertiLean.EndToEnd (generatedValueType_objectSource inlineHeader_eq)
open CertiLean.EndToEnd.GetOr0
open CertiLeanTest.Body.Shaped (getOr0Shapes getOr0Witness headerProgram headerRuntime getOr0Ready)

namespace CertiLeanTest.Body.CallSite

/-- The recording's header, `Config.lp64WithFacts true`, is the build of the inline-closure
header without imports. -/
theorem headerBuilt :
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context [] =
      .ok (EndToEnd.Config.lp64WithFacts getOr0.certified.input.inlineClosure).header :=
  inlineHeader_eq getOr0.certified.ready.inlineClosure

/-- The program of the C file of `getOr0`, checked against the replacement runtime header. -/
noncomputable abbrev callProgram : CheckedProgram :=
  headerProgram getOr0.certified.input.programCertificate [] headerBuilt

/-- The data runtime layers over `EndToEnd.dispatcherBase`. -/
noncomputable abbrev callRuntime : Concrete.Runtime.Interface :=
  headerRuntime callProgram

/-- The top-half primitives with the closure partial applications of `GlobalInfo.empty`. -/
abbrev primitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.withPartialApply GlobalInfo.empty

/-- The call relation of a module whose bodies call nothing. -/
def noCalls : Source.CallRel (CertiLean.Runtime.model primitives) :=
  fun _ _ _ _ _ => False

/-- `primitives` with the calls `noCalls`. -/
abbrev callPrimitives : CertiLean.Runtime.Primitives :=
  { primitives with call := noCalls }

/-- The emitter context of `getOr0` types its parameter at its LCNF type. -/
theorem parameterType :
    getOr0.certified.input.directContext.localType getOr0.certified.input.parameter.fvarId =
      some getOr0.certified.input.parameter.type := by
  kernel_rfl

/-- The result type of the recorded declaration is `UInt32`. -/
theorem resultType : getOr0.certified.input.declaration.type = EndToEnd.uint32 := by
  kernel_rfl

/-- The parameters of the recorded declaration are the transcribed `parameter`. -/
theorem parameters : getOr0.certified.input.declaration.params.toList = [parameter] :=
  getOr0.certified.ready.parameters_eq.trans (congrArg (· :: []) parameter_eq)

/-- **The source execution of `getOr0` on `none`.** The `cases` selects the `none` arm, whose
literal `let` binds `_x.2` to `0`, which the body returns. -/
theorem noneExecution :
    Exec (CertiLean.Runtime.model callPrimitives) JoinEnv.empty (entryState none) code
      (.returned (.scalar (.uint32 0))
        ((entryState none).write (uniqFVarId 2) (.scalar (.uint32 0)))) :=
  .cases rfl rfl rfl
    (.letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint32) (.return rfl))

/-- **The source execution of `getOr0` on `some 5`.** The `cases` selects the `some` arm: the
projection `let` reads the field `.tagged 5` of the constructor at address 0, the unbox `let`
gives the `UInt32` `5`, which the body returns. -/
theorem someExecution :
    Exec (CertiLean.Runtime.model callPrimitives) JoinEnv.empty (entryState (some 5)) code
      (.returned (.scalar (.uint32 5))
        (((entryState (some 5)).write (uniqFVarId 3) (.tagged 5)).write (uniqFVarId 4)
          (.scalar (.uint32 5)))) :=
  .cases rfl rfl rfl
    (.letStep (.objectProjection rfl (CertiLean.Runtime.ObjectProjection.constructor rfl rfl rfl))
      (.letStep (.unbox rfl CertiLean.Runtime.UnboxEvaluation.uint32) (.return rfl)))

/-- The recorded callee: a `GeneratedCallee` of `callProgram` and `callRuntime` with the
recording's base context, declaration, body, emitter context and lowered function. -/
theorem getOr0Callee :
    ∃ callee : GeneratedCallee callProgram callRuntime,
      callee.baseContext = getOr0.certified.input.resolved.context getOr0.certified.input.runtime ∧
        callee.declaration = getOr0.certified.input.declaration ∧ callee.code = code ∧
        callee.directContext = getOr0.certified.input.directContext ∧
        callee.lowered = getOr0.certified.input.lowered := by
  obtain ⟨callee, base_eq, declaration_eq, code_eq', context_eq, lowered_eq⟩ :=
    getOr0.certified.ready.generatedCallee parameterType callProgram callRuntime
  exact ⟨callee, base_eq, declaration_eq, code_eq'.trans code_eq, context_eq, lowered_eq⟩

/-- **The call of `getOr0` on `none`.** Every premise of
`ShapedBodyReady.clightCallRun_of_arguments` is discharged: the recorded callee
(`getOr0Callee`), the body certificate `getOr0Ready`, no calls, the argument `.tagged 0` of the
generated type of the parameter, with every shape, in the empty heap, whose objects lie below
`next`, and the source execution `noneExecution`. The Clight function of `getOr0` returns the
`UInt32` `0` to the caller, in the caller's state. -/
theorem noneCallRun :
    ClightCallRun callProgram callRuntime Program.GeneratedMainInlineHeader.identifiers.projection
      getOr0.certified.function (GeneratedValueType · EndToEnd.uint32) [(objectSource none).2]
      (objectSource none).1 (objectSource none).1 (.scalar (.uint32 0)) := by
  obtain ⟨callee, base_eq, declaration_eq, code_eq, context_eq, lowered_eq⟩ := getOr0Callee
  have params : callee.declaration.params.toList = [parameter] := by
    rw [declaration_eq]
    exact parameters
  have ready :
      ShapedBodyReady getOr0.certified.input.programCertificate callProgram callRuntime
        Program.GeneratedMainInlineHeader.identifiers.projection
        [getOr0.certified.input.declaration] primitives (fun _ => none) callee getOr0Shapes
        callee.code := by
    rw [code_eq]
    exact getOr0Ready context_eq
  have typed : ParametersTyped callee.declaration.params.toList [(objectSource none).2] := by
    rw [params]
    exact .cons (generatedValueType_objectSource rfl none) .nil
  have shaped :
      ParametersShaped getOr0Shapes (objectSource none).1.heap callee.declaration.params.toList
        [(objectSource none).2] := by
    rw [params]
    exact And.intro (Shaped.tagged_zero _ _) trivial
  have below : (objectSource none).1.HeapBelowNext := by
    intro _ _ found
    cases found
  obtain ⟨entry, bound, run⟩ :=
    ShapedBodyReady.clightCallRun_of_arguments callee rfl base_eq ready (R := noCalls)
      (fun _ _ _ _ _ call => False.elim call) (fun _ _ _ _ _ typed => False.elim typed.2)
      (fun _ _ _ _ _ typed => False.elim typed.2) typed shaped below
  rw [params] at bound
  obtain rfl : entry = entryState none := Option.some.inj (bound.symm.trans rfl)
  rw [code_eq] at run
  have result := run noneExecution
  rw [lowered_eq, declaration_eq, resultType] at result
  exact result

/-- **The call of `getOr0` on `some 5`.** As `noneCallRun`, on the argument `.heap 0`, the
`Option.some` constructor object at address 0 of `(objectSource (some 5)).1`, which has the
generated type of the parameter and the claimed `Option` shape (it matches the layout of
`Option.some`), in a heap whose one object lies below `next = 1`, with the source execution
`someExecution`. The Clight function of `getOr0` returns the `UInt32` `5` to the caller, in the
caller's state. -/
theorem someCallRun :
    ClightCallRun callProgram callRuntime Program.GeneratedMainInlineHeader.identifiers.projection
      getOr0.certified.function (GeneratedValueType · EndToEnd.uint32) [(objectSource (some 5)).2]
      (objectSource (some 5)).1 (objectSource (some 5)).1 (.scalar (.uint32 5)) := by
  obtain ⟨callee, base_eq, declaration_eq, code_eq, context_eq, lowered_eq⟩ := getOr0Callee
  have params : callee.declaration.params.toList = [parameter] := by
    rw [declaration_eq]
    exact parameters
  have ready :
      ShapedBodyReady getOr0.certified.input.programCertificate callProgram callRuntime
        Program.GeneratedMainInlineHeader.identifiers.projection
        [getOr0.certified.input.declaration] primitives (fun _ => none) callee getOr0Shapes
        callee.code := by
    rw [code_eq]
    exact getOr0Ready context_eq
  have typed :
      ParametersTyped callee.declaration.params.toList [(objectSource (some 5)).2] := by
    rw [params]
    exact .cons (generatedValueType_objectSource rfl (some 5)) .nil
  have shaped :
      ParametersShaped getOr0Shapes (objectSource (some 5)).1.heap
        callee.declaration.params.toList [(objectSource (some 5)).2] := by
    rw [params]
    exact And.intro
      (Shaped.of_holds
        (.constructorHeap _ 0 _ rfl (.ofInfo someInfo) (.tail _ (.head _))
          ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩))
      trivial
  have below : (objectSource (some 5)).1.HeapBelowNext :=
    CertiLean.Runtime.State.empty.allocate_heapBelowNext _ (by
      intro _ _ found
      cases found)
  obtain ⟨entry, bound, run⟩ :=
    ShapedBodyReady.clightCallRun_of_arguments callee rfl base_eq ready (R := noCalls)
      (fun _ _ _ _ _ call => False.elim call) (fun _ _ _ _ _ typed => False.elim typed.2)
      (fun _ _ _ _ _ typed => False.elim typed.2) typed shaped below
  rw [params] at bound
  obtain rfl : entry = entryState (some 5) := Option.some.inj (bound.symm.trans rfl)
  rw [code_eq] at run
  have result := run someExecution
  rw [lowered_eq, declaration_eq, resultType] at result
  exact result

/-- **The source execution of `getOr0` on `none` in the closed empty module.** As
`noneExecution`, in the model of `Source.Model.prims.closeCalls []`. -/
theorem noneModuleExecution :
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [])) JoinEnv.empty
      (entryState none) code
      (.returned (.scalar (.uint32 0))
        ((entryState none).write (uniqFVarId 2) (.scalar (.uint32 0)))) :=
  .cases rfl rfl rfl
    (.letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint32) (.return rfl))

/-- **The source execution of `getOr0` on `some 5` in the closed empty module.** As
`someExecution`, in the model of `Source.Model.prims.closeCalls []`. -/
theorem someModuleExecution :
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [])) JoinEnv.empty
      (entryState (some 5)) code
      (.returned (.scalar (.uint32 5))
        (((entryState (some 5)).write (uniqFVarId 3) (.tagged 5)).write (uniqFVarId 4)
          (.scalar (.uint32 5)))) :=
  .cases rfl rfl rfl
    (.letStep (.objectProjection rfl (CertiLean.Runtime.ObjectProjection.constructor rfl rfl rfl))
      (.letStep (.unbox rfl CertiLean.Runtime.UnboxEvaluation.uint32) (.return rfl)))

/-- **The counted call of `getOr0` on `none`.** Every premise of `lower_countedCallRun` is
discharged: the empty module, no Clight functions, the recorded callee (`getOr0Callee`), the body
certificate `CountedBodyReady.shaped getOr0Ready` at `headroom` and the floor `0`, the argument
`.tagged 0` of the generated parameter type in the empty heap, the entry shapes
(`HeapInvariant.bindParams_enter`), the source execution `noneModuleExecution`, and the empty
final heap. From `CountsReady headroom` at the call, the Clight function of `getOr0` returns the
`UInt32` `0` to the caller in the caller's state, with `CountsReady finalHeadroom`. -/
theorem noneCountedCallRun (headroom finalHeadroom : Nat) :
    CountedClightCallRun callProgram callRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection getOr0.certified.function
      (GeneratedValueType · EndToEnd.uint32) headroom finalHeadroom [(objectSource none).2]
      (objectSource none).1 (objectSource none).1 (.scalar (.uint32 0)) := by
  obtain ⟨callee, base_eq, declaration_eq, code_eq, context_eq, lowered_eq⟩ := getOr0Callee
  have params : callee.declaration.params.toList = [parameter] := by
    rw [declaration_eq]
    exact parameters
  have ready :
      CountedBodyReady getOr0.certified.input.programCertificate callProgram callRuntime
        Program.GeneratedMainInlineHeader.identifiers.projection []
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [])) (fun _ => none) callee
        getOr0Shapes true headroom (fun _ => 0) callee.code := by
    rw [code_eq]
    exact .shaped (getOr0Ready context_eq)
  have typed : ParametersTyped callee.declaration.params.toList [(objectSource none).2] := by
    rw [params]
    exact .cons (generatedValueType_objectSource rfl none) .nil
  have shaped :
      ParametersShaped getOr0Shapes (objectSource none).1.heap callee.declaration.params.toList
        [(objectSource none).2] := by
    rw [params]
    exact And.intro (Shaped.tagged_zero _ _) trivial
  have below : (objectSource none).1.HeapBelowNext := by
    intro _ _ found
    cases found
  have bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls []))
        callee.declaration.params.toList [(objectSource none).2]
        (Source.Model.enter (objectSource none).1) = some (entryState none) := by
    rw [params]
    rfl
  have execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [])) JoinEnv.empty
        (entryState none) callee.code
        (.returned (.scalar (.uint32 0))
          ((entryState none).write (uniqFVarId 2) (.scalar (.uint32 0)))) := by
    rw [code_eq]
    exact noneModuleExecution
  have result :=
    lower_countedCallRun (finalHeadroom := finalHeadroom) rfl
      (fun _ member => False.elim (by cases member))
      (fun _ _ _ _ _ _ _ member => False.elim (by cases member))
      (CallsRefine.of_eq_none fun _ _ _ _ _ _ => rfl) callee base_eq
      ready typed bound (HeapInvariant.bindParams_enter shaped below bound)
      (fun _ _ positive _ => absurd positive (Nat.lt_irrefl 0)) execution
      (fun _ _ found => by cases found)
  rw [lowered_eq, declaration_eq, resultType] at result
  exact result

/-- **The counted call of `getOr0` on `some 5`.** As `noneCountedCallRun`, on the argument
`.heap 0`, the `Option.some` constructor object at address 0 of `(objectSource (some 5)).1`, with
the source execution `someModuleExecution`. The final heap holds only that constructor, with
count `1`, which has room for increments by `finalHeadroom` when `1 + finalHeadroom < 2 ^ 31`
(`fits`). -/
theorem someCountedCallRun (headroom : Nat) {finalHeadroom : Nat}
    (fits : 1 + finalHeadroom < 2 ^ 31) :
    CountedClightCallRun callProgram callRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection getOr0.certified.function
      (GeneratedValueType · EndToEnd.uint32) headroom finalHeadroom [(objectSource (some 5)).2]
      (objectSource (some 5)).1 (objectSource (some 5)).1 (.scalar (.uint32 5)) := by
  obtain ⟨callee, base_eq, declaration_eq, code_eq, context_eq, lowered_eq⟩ := getOr0Callee
  have params : callee.declaration.params.toList = [parameter] := by
    rw [declaration_eq]
    exact parameters
  have ready :
      CountedBodyReady getOr0.certified.input.programCertificate callProgram callRuntime
        Program.GeneratedMainInlineHeader.identifiers.projection []
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [])) (fun _ => none) callee
        getOr0Shapes true headroom (fun _ => 0) callee.code := by
    rw [code_eq]
    exact .shaped (getOr0Ready context_eq)
  have typed :
      ParametersTyped callee.declaration.params.toList [(objectSource (some 5)).2] := by
    rw [params]
    exact .cons (generatedValueType_objectSource rfl (some 5)) .nil
  have shaped :
      ParametersShaped getOr0Shapes (objectSource (some 5)).1.heap
        callee.declaration.params.toList [(objectSource (some 5)).2] := by
    rw [params]
    exact And.intro
      (Shaped.of_holds
        (.constructorHeap _ 0 _ rfl (.ofInfo someInfo) (.tail _ (.head _))
          ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩))
      trivial
  have below : (objectSource (some 5)).1.HeapBelowNext :=
    CertiLean.Runtime.State.empty.allocate_heapBelowNext _ (by
      intro _ _ found
      cases found)
  have bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls []))
        callee.declaration.params.toList [(objectSource (some 5)).2]
        (Source.Model.enter (objectSource (some 5)).1) = some (entryState (some 5)) := by
    rw [params]
    rfl
  have execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [])) JoinEnv.empty
        (entryState (some 5)) callee.code
        (.returned (.scalar (.uint32 5))
          (((entryState (some 5)).write (uniqFVarId 3) (.tagged 5)).write (uniqFVarId 4)
            (.scalar (.uint32 5)))) := by
    rw [code_eq]
    exact someModuleExecution
  have result :=
    lower_countedCallRun (finalHeadroom := finalHeadroom) rfl
      (fun _ member => False.elim (by cases member))
      (fun _ _ _ _ _ _ _ member => False.elim (by cases member))
      (CallsRefine.of_eq_none fun _ _ _ _ _ _ => rfl) callee base_eq
      ready typed bound (HeapInvariant.bindParams_enter shaped below bound)
      (fun _ _ positive _ => absurd positive (Nat.lt_irrefl 0)) execution
      (fun address object found => by
        by_cases zero : address = 0
        · subst zero
          obtain rfl := Option.some.inj (found.symm.trans rfl)
          exact ⟨⟨_, _, _, rfl⟩, fits, by intro uncounted; cases uncounted⟩
        · have empty : (objectSource (some 5)).1.heap address = none := ite_eq_right zero
          cases empty.symm.trans found)
  rw [lowered_eq, declaration_eq, resultType] at result
  exact result

/-- **The recorded `getOr0` refines in the model of its closed calls (compiler IR → C refinement).** The
closing theorem `Closing.Input.shapedCallRefines_of_validateShaped` at the recorded input, its
inline-closure header (`getOr0.certified.ready.inlineClosure`), the recorded callee of
`Closing.Input.ObjectReady.generatedCallee`, the shape context `getOr0Shapes` and the witness
`getOr0Witness`, whose check on the recorded body the kernel evaluates. -/
theorem recordedCallRefines :
    ShapedCallRefines callProgram callRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims getOr0Shapes
      getOr0.certified.function getOr0.certified.input.declaration getOr0.certified.input.code := by
  obtain ⟨callee, base_eq, declaration_eq, body_eq, context_eq, lowered_eq⟩ :=
    getOr0.certified.ready.generatedCallee parameterType callProgram callRuntime
  refine getOr0.certified.input.shapedCallRefines_of_validateShaped
    getOr0.certified.ready.inlineClosure callee base_eq declaration_eq body_eq lowered_eq
    (witness := getOr0Witness) ?_
  have recorded : getOr0.certified.input.code = code := code_eq
  rw [recorded]
  obtain ⟨callee, _⟩ := callee
  cases callee
  dsimp only at context_eq
  subst context_eq
  show _ = true
  validate_rfl

end CertiLeanTest.Body.CallSite
