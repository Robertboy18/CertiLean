/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Ground.SourceCalls
import CertiLeanTest.Program.Ground

/-!
# The value of ground bodies in the source semantics

`ToClight.groundOf?_returns` holds for every program, body and state. Here its premises have
instances at the closed model of every program over the modeled externs and the `Array` calls
(`Primitives.withArrayCalls`, `Primitives.closeCallsAt`) with no declaration with a body named
after an `Array` extern, and `groundTable` is evaluated on a recording.

* `stringBody` is the body `let x := "a"; return x`. `groundOf?` reads `.string "a"` from it
  (`stringBody_ground`), it has a run from the empty state (`stringBody_runs`), and every run of it
  from a state whose heap lies below its next address returns a value that is `.string "a"` in its
  final heap, which keeps every object of the state and lies below its next address
  (`stringBody_returns`).
* On the recording of `origin`, `colors`, `greeting` and `nested`
  (`CertiLeanTest.Program.Ground`), `groundTable` gives each of the four constants the value that
  `pointerGroundValue?` reads from its pointer global in the C of the recording (`origin_table`,
  `colors_table`, `greeting_table`, `nested_table`), the value whose static object graph the
  pointer global points to in the initial memory of the program (`initialMemory_represents`).
* `groundNamesCheck` holds on the recording (`names_check`): its names are distinct, no name of
  its table is a modeled extern and no declaration with a body is named after an `Array` extern or
  a function that builds a `Name`. So in the closed model of the recording over the modeled
  externs, the `Array` calls and the calls that build a `Name`, every
  run of the body of `origin` returns a value that is the point `⟨3, 4⟩` in its
  final heap (`origin_source`, `GroundSource`).
-/

namespace CertiLeanTest.Program.GroundSource

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC.ToClight
open CertiLeanTest.Program.Ground

/-- The body `let x := "a"; return x`. -/
def stringBody : Code .impure :=
  .let ⟨⟨`x⟩, `x, .const ``String [], .lit (.str "a")⟩ (.return ⟨`x⟩)

/-- `groundOf?` reads the string `"a"` from `stringBody`, with no ground constant. -/
theorem stringBody_ground :
    groundOf? (fun _ => none) (fun _ => none) [] stringBody = some (.string "a") := by
  kernel_rfl

/-- `stringBody` has a run from the empty state, in the closed model of every program over the
modeled externs and the `Array` calls. -/
theorem stringBody_runs (globals : GlobalInfo) (P : List (Decl .impure)) :
    ∃ outcome,
      Exec (Runtime.model (Source.Model.prims.withArrayCalls.closeCallsAt globals P)) .empty
      Runtime.State.empty stringBody outcome :=
  ⟨_, .letStep (.literal (Runtime.LiteralEvaluation.string (limits := RuntimeLimits.lean64)))
    (.return (by simp [Runtime.model, Runtime.State.read, Runtime.State.write]; rfl))⟩

/-- Every run of `stringBody` in the closed model of a program over the modeled externs and the
`Array` calls, with no declaration with a body named after an `Array` extern, `ByteArray.mk` or a
function that builds a `Name`, from a state whose heap lies below its next address, returns a value
that is the string `"a"` in its final heap, which keeps every object of the state and lies below its
next address: `groundOf?_returns` with the literal and box steps of the model, no ground constant
(`groundCallsIn_none`, where no function that builds a `Name` has a closed call:
`nameStepsIn_of_not_call`), the `Array` and `ByteArray.mk` steps of the closed calls
(`arraySteps_closedCall`, `byteArrayMkSteps_closedCall`) and the empty locals (`LocalsHold.nil`). -/
theorem stringBody_returns {globals : GlobalInfo} {P : List (Decl .impure)}
    (notArray : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ groundArrayNames)
    (notName : ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      declaration.name ∉ nameOpNames) {joins : JoinEnv}
    {state : (Runtime.model (Source.Model.prims.withArrayCalls.closeCallsAt globals P)).State}
    {outcome :
      ExecResult (Runtime.model (Source.Model.prims.withArrayCalls.closeCallsAt globals P))}
    (run :
      Exec (Runtime.model (Source.Model.prims.withArrayCalls.closeCallsAt globals P)) joins state
        stringBody outcome)
    (below : state.HeapBelowNext) :
    ∃ (value : Runtime.Value) (final : Runtime.State),
      outcome = .returned value final ∧
        SourceGround (fun _ => none) final.heap value (.string "a") ∧
        (∀ address object, state.heap address = some object →
          final.heap address = some object) ∧ final.HeapBelowNext :=
  groundOf?_returns (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩ rfl
    (groundCallsIn_none (nameStepsIn_of_not_call fun _ member _ _ _ _ call => by
      rcases Source.closedCall_cases call with step | ⟨declaration, declarationMember, named, body,
        value_eq, -⟩
      · exact not_call_withArrayCalls_name member step
      · exact notName declaration declarationMember body value_eq (named ▸ member)))
    (by intro _ _ _ _ _ _ _ found; simp at found)
    (arraySteps_closedCall
      (primitives := Source.Model.prims.withArrayCalls.withPartialApply globals)
      (prim := Source.Model.prims.withArrayCalls.call) arraySteps_withArrayCalls
      (fun declaration member body value_eq mem =>
        notArray declaration member body value_eq (List.mem_append_left _ mem))
      fun _ _ _ _ _ call => call)
    (byteArrayMkSteps_closedCall
      (primitives := Source.Model.prims.withArrayCalls.withPartialApply globals)
      (prim := Source.Model.prims.withArrayCalls.call) byteArrayMkSteps_withArrayCalls
      (fun declaration member body value_eq named =>
        notArray declaration member body value_eq
          (List.mem_append_right _ (List.mem_singleton.mpr named)))
      fun _ _ _ _ _ call => call)
    run below (LocalsHold.nil _) stringBody_ground

/-- `groundTable` gives `origin` the value that its pointer global reads. -/
theorem origin_table :
    (groundTable Ground.origin.certified.record.localDeclarations.toList).lookup
        ``CertiLeanTest.Program.Ground.origin =
      pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_origin" :=
  (show _ = some (ToGround.toGround Ground.origin) by kernel_rfl).trans origin_read.symm

/-- `groundTable` gives `colors` the value that its pointer global reads. -/
theorem colors_table :
    (groundTable Ground.origin.certified.record.localDeclarations.toList).lookup
        ``CertiLeanTest.Program.Ground.colors =
      pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_colors" :=
  (show _ = some (ToGround.toGround Ground.colors) by kernel_rfl).trans colors_read.symm

/-- `groundTable` gives `greeting` the value that its pointer global reads. -/
theorem greeting_table :
    (groundTable Ground.origin.certified.record.localDeclarations.toList).lookup
        ``CertiLeanTest.Program.Ground.greeting =
      pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_greeting" :=
  (show _ = some (ToGround.toGround Ground.greeting) by kernel_rfl).trans greeting_read.symm

/-- `groundTable` gives `nested` the value that its pointer global reads. -/
theorem nested_table :
    (groundTable Ground.origin.certified.record.localDeclarations.toList).lookup
        ``CertiLeanTest.Program.Ground.nested =
      pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_nested" :=
  (show _ = some (ToGround.toGround Ground.nested) by kernel_rfl).trans nested_read.symm

/-- The names of the declarations of the recording are distinct, no name of its table is a
modeled extern and no declaration with a body is named after an `Array` extern or a function that
builds a `Name`. -/
theorem names_check :
    groundNamesCheck Ground.origin.certified.record.localDeclarations.toList = true := by
  decide +kernel

/-- In the closed model of the recording over the modeled externs, the `Array` calls and the calls
that build a `Name`, for every `globals`, the declaration of `origin` has a body every run of
which, from a state whose heap lies below its next address, returns a value that is the point
`⟨3, 4⟩` in its final heap, the value that the pointer global of `origin` reads (`origin_read`):
`groundSource_of_check` with `names_check`. -/
theorem origin_source (globals : GlobalInfo) :
    GroundSource globals Ground.origin.certified.record.localDeclarations.toList
      ``CertiLeanTest.Program.Ground.origin (ToGround.toGround Ground.origin) :=
  groundSource_of_check names_check (origin_table.trans origin_read) globals

end CertiLeanTest.Program.GroundSource
