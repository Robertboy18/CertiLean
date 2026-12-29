/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.PatternInputs

/-! # Calls executing a table of joint argument patterns

Start with the claim actually generated for this declaration, using
its exact caller contract. The checked program is closed and all its
runtime calls are functional. The run at the observed arguments therefore
determines the result of every execution at that caller.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Pattern
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open Closing Closing.Input

/-- Each mode must supply the matching checked source-to-C refinement. -/
inductive Evidence (i : Input) : Mode → Prop where
  | shaped (ctx : ShapeContext) (fields : ClaimContext) (inline : i.inlineClosure = true)
      (members : List (Decl .impure))
      (runs : ScalarShapedCallRefines (i.headerProgram inline) (i.headerRuntime inline)
        Field.ids Source.Model.prims ctx fields members i.function i.declaration i.code) :
      Evidence i (.shaped ctx fields)
  | route (need : RouteNeeds) (members : List (Decl .impure)) (small : Bool)
      (runs : HeaderRouteModuleCallRefines need i.program members i.function i.declaration i.code
        .none small []) :
      Evidence i (.route need)
  | counted (inline : i.inlineClosure = true) (p : Runtime.Primitives) (final : Nat)
      (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
      (unbox : p.unbox = Runtime.UnboxEvaluation .little)
      (runs : TaggedArgumentsCountedRefines (i.headerProgram inline) (i.headerRuntime inline)
        Field.ids p i.function i.declaration i.code 0 final) :
      Evidence i .counted

private theorem Evidence.steps {i : Input} {mode facts result fuel}
    (evidence : Evidence i mode) (frame : Frame i facts)
    (checked : check result fuel (locals i facts) i.code)
    (call : ClightCall i.program i.treeRuntime) (rep : Rep i mode facts call) :
    ∃ value memory traces,
      ClightSemantics.Steps (clightModel i.program i.treeRuntime)
        (Clight1FunctionEntry i.program i.treeRuntime)
        (.calling (.internal i.function) call.arguments .stop call.memory) traces
        (.returning value .stop memory) ∧ value = scalarValue result := by
  obtain ⟨s, vs, reserved, a, observed, typed, ready, memory, args, cast⟩ := rep
  cases evidence with
  | shaped ctx fields inline members runs =>
    have loaded : ScalarShapedCallRefines i.program i.treeRuntime Field.ids Source.Model.prims ctx
        fields members i.function i.declaration i.code := by
      unfold Closing.Input.treeRuntime
      rw [i.program_eq_headerProgram inline]
      exact runs
    obtain ⟨first, final, bound, exec⟩ := frame.executes checked observed
      (Source.Model.prims.closeCalls members) rfl rfl
    obtain ⟨rel, scalar, valid⟩ := memory
    obtain ⟨value, _, _, _, steps, _, _, _, valueRel, _⟩ :=
      loaded vs s first final _ typed ready.1 ready.2 bound exec reserved a call.memory
        call.arguments i.function (ClightSemantics.emptyLocalEnvironment _)
        (fun _ => none) .stop .one rel scalar valid args cast
    obtain ⟨_, returned⟩ := steps.returning_of_callReturn
    exact ⟨value, _, _, returned, valueRel.eq_scalarValue⟩
  | route need members small runs =>
    have loaded := RouteModuleCallRefinesOver.builtRuns (runs _ (Field.runtime i.program))
      (fun _ => .undefined)
    obtain ⟨first, final, bound, exec⟩ := frame.executes checked observed
      ((Source.Model.primsAt small).closeCalls members) rfl rfl
    have actual : a.ArgumentsRelation (nonvoidEntries i.declaration.params.toList vs) call.arguments := by
      rw [nonvoidEntries_of_nonvoid (by
        intro p mem
        simpa using List.all_eq_true.mp frame.present p mem)]
      exact args
    obtain ⟨value, _, _, _, steps, _, _, _, _, valueRel, _⟩ :=
      loaded vs s first _ final typed bound exec reserved a call.memory call.arguments
        memory actual cast i.function (ClightSemantics.emptyLocalEnvironment _)
        (fun _ => none) .stop .one
    obtain ⟨_, returned⟩ := steps.returning_of_callReturn
    exact ⟨value, _, _, returned, valueRel.eq_scalarValue⟩
  | counted inline p room lit unbox runs =>
    have loaded : TaggedArgumentsCountedRefines i.program i.treeRuntime Field.ids p
        i.function i.declaration i.code 0 room := by
      unfold Closing.Input.treeRuntime
      rw [i.program_eq_headerProgram inline]
      exact runs
    obtain ⟨first, final, bound, exec⟩ := frame.executes checked observed p lit unbox
    obtain ⟨release, tags, inputs⟩ := ready
    obtain ⟨rel, counts, valid⟩ := memory
    obtain ⟨value, _, _, _, steps, _, _, _, _, valueRel, _⟩ :=
      loaded vs s first _ final release tags inputs typed bound exec
        reserved a call.memory call.arguments rel counts valid args cast
    exact ⟨value, _, _, steps, valueRel.eq_scalarValue⟩

/-- The result encoding is injective at this source type. The checker
must return exactly that encoding for the selected combination of inputs. -/
theorem total (i : Input) (graph : Mixed.Closed i) (mode : Mode) (evidence : Evidence i mode)
    (facts : List Fact) (frame : Frame i facts) (sig : Mixed.signature i (slots facts))
    (ok : valid i mode facts = true)
    {B : Type} (enc : B → Scalar)
    (inj : ∀ b b', scalarValue (enc b) = scalarValue (enc b') → b = b')
    (result : B) (fuel : Nat) (checked : check (enc result) fuel (locals i facts) i.code) :
    TotalCorrect (clightSystem i.program i.treeRuntime i.function)
      ((inputs i mode facts frame sig ok).atCalls fun _ _ h => h)
      (clightOutputs i.program i.treeRuntime (fun b => scalarValue (enc b)) inj)
      (fun _ => result) := by
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightSystem_deterministic_of_externalCallsClosed closed
      (graph.functional Field.ids) member hx.2) ?_
  rintro _ call ⟨rep, hk⟩
  obtain ⟨value, _, _, steps, eq⟩ := evidence.steps frame checked call rep
  exact ⟨value, clightSystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) steps, eq⟩

end CertiLean.EndToEnd.Pattern
