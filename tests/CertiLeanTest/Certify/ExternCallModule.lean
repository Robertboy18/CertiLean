/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Line
import CertiLean.EndToEnd.Closing.Module
import CertiLean.Simulation.Concrete.StraightLine.UInt8DecEq
import CertiLean.Tactic.Body.Profile
import CertiLean.Tactic.Body.Search
import CertiLean.Tactic.Certify.Record
import CertiLean.Tactic.Kernel

/-!
# `lower_refines_of_callsRefine` on a module whose body calls an extern

`isZero x = (x == 0)` on `UInt8`. Its impure body is `_x.2 := 0`, then
`_x.3 := UInt8.decEq x _x.2` (a call of the extern `lean_uint8_dec_eq`), and it returns `_x.3`
(`code_eq`).

* `input`: the emitted function of `isZero` in the C file of its recording under `Config.lp64`,
  with the facts of the evaluation (`valid`, `checks`, kernel evaluations). `ready`: the
  readiness of the line route, by one kernel evaluation of `lineCalleeCheck`.
* `functions`: the Clight function of `isZero` at `isZero`, and at `UInt8.decEq` the header
  function `UInt8DecEqHeaderClight.function` with the parameters `a1` and `a2`, the table body
  that the lowered file adds under `lean_uint8_dec_eq` (`decEqTarget`).
* `bodyReady`: the body validator (`body_ready` under `BodyProfile.dispatcher`, with the call
  table `[decEqTarget]`) certifies the body over `functions`, the extern call by the case
  `CalleeBodyReadyWith.externCall`. `readyCallee`: the `ReadyCallee` of `isZero` from it.
* `primitiveRuns`: the primitive calls refine over `functions` (`CallsRefine.or` of
  `CallsRefine.of_eq_none` at `isZero`, which no primitive call answers, and
  `UInt8DecEq.callsRefine`). This map gives `UInt8.decEq`, a name the primitives call, a
  function, so the premise `primitiveCalls` of `lower_refines` fails for it; the premise
  `primitiveRuns` of `lower_refines_of_callsRefine` holds.
* `callsRefine`, `clightCallRun`: `lower_refines_of_callsRefine` with `readyCallee` and
  `primitiveRuns`. The closed calls of the module refine, and for every `x` the run of the body
  (`execution`, which returns `boolVal (decide (x = 0))`) is a `ClightCallRun` of the emitted
  function of `isZero`. `clightCallRun_zero` is the run at `x = 0`, which returns `1`.

The extern is `UInt8.decEq`, whose table body the lowered file defines (`ToClight.headerBodies`),
as it defines that of `lean_uint32_add` for `UInt32.add` (`addOne` of `Certify/HeaderCall.lean`).
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd

namespace CertiLeanTest.Certify.ExternCallModule

/-- Whether a byte is zero, which Lean's compiler compiles to a call of `UInt8.decEq`. -/
def isZero (x : UInt8) : Bool := x == 0

certilean_record isZero

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 isZero.certified.record

/-- The facts of every stage of `evaluation`. -/
theorem valid : evaluation.Valid Config.lp64 isZero.certified.record :=
  evaluate_valid evaluation_eq

/-- The typed initialization sections built for the recording. -/
kernel_eval sections : Clight.GeneratedSections :=
  Clight.build isZero.certified.record.moduleName isZero.certified.record.emitEnvironment
    isZero.certified.record.localDeclarations

/-- The checks of `evaluation` that `evaluate` does not compute: the rendering of its typed
sections, and the freshness of its lowered names for the LP64 prelude. -/
theorem checks : evaluation.Checks Config.lp64Facts isZero.certified.record where
  render_eq := valid.render_eq_of_build sections_eq <| by
    simp only [sections, Clight.GeneratedSections.render,
      InitializationClight.Program.render, InitializationClight.Section.render,
      InitializationClight.importedDeclarationText,
      InitializationClight.renderStatements, InitializationClight.Statement.render,
      Surface.Expr.render, Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The emitted function of `isZero`, the only definition of the evaluation. -/
def input : Closing.Input where
  recording := isZero.certified.record
  evaluation := evaluation
  inlineClosure := false
  valid := valid
  checks := checks.defined
  filtered := false
  kept _ := checks.withoutDefined_eq
  clight1 := Bool.noConfusion
  definable := checks.definesOnly _ _
  index := 0
  index_lt := by decide +kernel

/-- The readiness of the line route for `input`, by one kernel evaluation of
`lineCalleeCheck`. -/
theorem ready : input.LineCalleeReady :=
  Closing.Input.of_lineCalleeCheck _ (by decide +kernel)

/-- The declaration of `input` is `isZero`. -/
theorem declaration_name : input.declaration.name = ``isZero := by kernel_rfl

/-- The parameter `x` of `isZero`. -/
def parameter : Param .impure where
  fvarId := ⟨.num `_uniq 1⟩
  binderName := .num `x 1
  type := .const ``UInt8 []
  borrow := false

/-- The impure body of `isZero`: the literal `_x.2 := 0` and the call
`_x.3 := UInt8.decEq x _x.2`, which it returns. -/
abbrev code : Code .impure :=
  .let { fvarId := ⟨.num `_uniq 2⟩, binderName := .num `_x 2, type := .const ``UInt8 [],
         value := .lit (.uint8 0) }
    (.let { fvarId := ⟨.num `_uniq 3⟩, binderName := .num `_x 3, type := .const ``UInt8 [],
            value := .fap ``UInt8.decEq #[.fvar ⟨.num `_uniq 1⟩, .fvar ⟨.num `_uniq 2⟩] }
      (.return ⟨.num `_uniq 3⟩))

/-- The body of `input` is `code`. -/
theorem code_eq : input.code = code := by kernel_rfl

/-- The parameters of `input` are `[parameter]`. -/
theorem params_eq : input.declaration.params.toList = [parameter] := by kernel_rfl

/-- The identifier of the first parameter `a1` of `lean_uint8_dec_eq`. -/
abbrev first : Clight.Ident := LP64ClightContext.sourceIdentifier "a1"

/-- The identifier of the second parameter `a2` of `lean_uint8_dec_eq`. -/
abbrev second : Clight.Ident := LP64ClightContext.sourceIdentifier "a2"

/-- The two parameters of `lean_uint8_dec_eq` are distinct. -/
theorem distinct : first ≠ second := by decide +kernel

/-- The Clight functions of the module: the emitted function of `isZero` at `isZero`, and the
header function of `lean_uint8_dec_eq` at `UInt8.decEq` (`UInt8DecEq.functions`). -/
def functions : Name → Option Clight.Function := fun name =>
  (if name = ``isZero then some input.function else none).or
    (UInt8DecEq.functions first second name)

/-- The module `[isZero]`. -/
abbrev P : List (Decl .impure) := [input.declaration]

/-- The top-half primitives with the partial applications at the arities of `P`. -/
abbrev primitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)

/-- The call target of `UInt8.decEq`: the header function of `lean_uint8_dec_eq`, which the
lowered file, and so the assembled program, defines under the identifier of `lean_uint8_dec_eq`
(`Closing.Input.lowered_function_mem`). -/
def decEqTarget : CallTarget input.program functions where
  name := ``UInt8.decEq
  identifier := LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq"
  function := UInt8DecEqHeaderClight.function first second
  functionLookup := by simp [functions, UInt8DecEq.functions]
  member := input.lowered_function_mem (by kernel_rfl)
  definitionNamesNodup := input.programCertificate.definitionNamesNodup

/-- **The body of `isZero` is certified over `functions`**: one kernel evaluation of the body
validator under `BodyProfile.dispatcher` with the call table `[decEqTarget]`; the call of
`UInt8.decEq` is the case `CalleeBodyReadyWith.externCall`. -/
theorem bodyReady :
    CalleeBodyReady input.programCertificate input.program (dispatcher input.program)
      dispatcherIds P primitives functions (ready.callee input.program (dispatcher input.program))
      input.code := by
  body_ready (BodyProfile.dispatcher input.program (GlobalInfo.ofDecls P))
    using .ofTargets [decEqTarget]

/-- `functions` maps `isZero` to its emitted function. -/
theorem lookup : functions input.declaration.name = some input.function := by
  rw [declaration_name]
  simp [functions]

/-- `isZero` as a `ReadyCallee` of `P` over `functions`. -/
def readyCallee :
    ReadyCallee input.programCertificate input.program (dispatcher input.program) dispatcherIds P
      primitives functions input.declaration :=
  ready.readyCallee lookup bodyReady

/-- Every declaration of `P` is a `ReadyCallee`. -/
def readyCallees :
    ∀ d ∈ P, ReadyCallee input.programCertificate input.program (dispatcher input.program)
      dispatcherIds P primitives functions d := fun _ member =>
  (List.mem_singleton.1 member) ▸ readyCallee

/-- **The primitive calls refine over `functions`**: no primitive call answers `isZero`, which
is not in `Source.primNames`, and the calls of `UInt8.decEq` refine over its header function
(`UInt8DecEq.callsRefine`). This is the premise `primitiveRuns` of
`lower_refines_of_callsRefine`. -/
theorem primitiveRuns :
    CallsRefine input.program (dispatcher input.program) dispatcherIds P functions
      Source.Model.prims.call :=
  CallsRefine.or
    (CallsRefine.of_eq_none fun name _ _ _ _ call => ite_eq_right fun same => by
      subst same
      exact absurd (Source.Model.Prim.mem_primNames call) (by decide +kernel))
    (UInt8DecEq.callsRefine _ _ _ distinct
      (fun d member named => by
        rw [List.mem_singleton.1 member, declaration_name] at named
        exact absurd named (by decide))
      (fun _ _ _ _ call => call))

/-- **The closed calls of `[isZero]` refine over `functions`** (`lower_refines_of_callsRefine`
with `readyCallees` and `primitiveRuns`). -/
theorem callsRefine :
    CallsRefine input.program (dispatcher input.program) dispatcherIds P functions
      (Source.Model.prims.closeCalls P).call :=
  (lower_refines_of_callsRefine (certified := input.programCertificate) rfl readyCallees
    (primsCall_outside fun _ member => by
      rw [List.mem_singleton.1 member, declaration_name]
      decide +kernel)
    primitiveRuns).1

/-- The closed model of the module `P` over the top-half primitives. -/
abbrev model : RuntimeModel := CertiLean.Runtime.model (Source.Model.prims.closeCalls P)

/-- The entry state of `isZero` on `x`: the parameter bound to the `UInt8` scalar `x` in the
frame of the empty state. -/
def entryState (x : UInt8) : CertiLean.Runtime.State :=
  (Source.Model.enter CertiLean.Runtime.State.empty).write parameter.fvarId (.scalar (.uint8 x))

/-- The state at the return of the body of `isZero` on `x`. -/
def finalState (x : UInt8) : CertiLean.Runtime.State :=
  ((entryState x).write ⟨.num `_uniq 2⟩ (.scalar (.uint8 0))).write ⟨.num `_uniq 3⟩
    (Source.Model.boolVal (decide (x = 0)))

/-- The argument `x` has the type of the parameter of `isZero`. -/
theorem typed (x : UInt8) :
    ParametersTyped input.declaration.params.toList [.scalar (.uint8 x)] := by
  rw [params_eq]
  exact .cons (.scalar (.uint8 x)) .nil

/-- `bindParams` binds the parameter of `isZero` to `x`. -/
theorem bound (x : UInt8) :
    bindParams model input.declaration.params.toList [.scalar (.uint8 x)]
      (Source.Model.enter CertiLean.Runtime.State.empty) = some (entryState x) := by
  rw [params_eq]
  rfl

/-- **The body of `isZero` calls `UInt8.decEq` and returns `boolVal (decide (x = 0))`**, for
every `x`, in the closed model of `P` (the row step `Source.Model.Prim.row`). -/
theorem execution (x : UInt8) :
    Exec model .empty (entryState x) input.code
      (.returned (Source.Model.boolVal (decide (x = 0))) (finalState x)) := by
  rw [code_eq]
  exact .letStep (.literal CertiLean.Runtime.LiteralEvaluation.uint8)
    (.letStep
      (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
        (Source.closedCall_prim (.row rfl)))
      (.return rfl))

/-- **The emitted function of `isZero` runs the body on Clight.** For every `x`, the run
`execution` is a `ClightCallRun` of `input.function` from the empty state, with the result
`boolVal (decide (x = 0))` (`lower_refines_of_callsRefine` with `readyCallees` and
`primitiveRuns`). -/
theorem clightCallRun (x : UInt8) :
    ClightCallRun input.program (dispatcher input.program) dispatcherIds input.function
      (GeneratedValueType · input.declaration.type) [.scalar (.uint8 x)]
      CertiLean.Runtime.State.empty
      (Source.Model.leave CertiLean.Runtime.State.empty (finalState x))
      (Source.Model.boolVal (decide (x = 0))) :=
  (lower_refines_of_callsRefine (certified := input.programCertificate) rfl readyCallees
    (primsCall_outside fun _ member => by
      rw [List.mem_singleton.1 member, declaration_name]
      decide +kernel)
    primitiveRuns).2 input.declaration (List.mem_singleton_self _) input.code ready.value
    input.function lookup _ _ _ _ _ (typed x) (bound x) (execution x)

/-- The run of `clightCallRun` at `x = 0` returns the `uint8_t` value `1`. -/
theorem clightCallRun_zero :
    ClightCallRun input.program (dispatcher input.program) dispatcherIds input.function
      (GeneratedValueType · input.declaration.type) [.scalar (.uint8 0)]
      CertiLean.Runtime.State.empty
      (Source.Model.leave CertiLean.Runtime.State.empty (finalState 0)) (.scalar (.uint8 1)) :=
  clightCallRun 0

end

/-- info: 'CertiLeanTest.Certify.ExternCallModule.clightCallRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clightCallRun

end CertiLeanTest.Certify.ExternCallModule
