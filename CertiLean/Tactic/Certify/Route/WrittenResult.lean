/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.WrittenPrefix

/-! # Total correctness of mixed constructor results -/

@[expose] public section
namespace CertiLean.EndToEnd.Written
open Lean Lean.Compiler.LCNF Closing Closing.Input
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim

universe u v w

/-- The source and target executions agree on the object and scalar fields
of the returned constructor. The entry world comes from the reached roots. -/
theorem totalChain (input : Input) (ready : input.LineCalleeReady)
    (header : input.header = Config.lp64Facts.header)
    (graph : Mixed.Closed input) (slots : Mixed.Slots) (sig : Mixed.signature input slots)
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (ds : List (LetDecl .impure)) (loc : Site) (tag : Nat) {A : Type u} {S : Type v} {B : Type w}
    (fields : ConstructorFields A) (slot : Slot S) (z : S)
    (pack : A → S → B) (result : B) (agree : pack fields.value z = result)
    (valid : Chain input.declaration.params.toList slots roots input.code ds loc tag
      fields.images (slot.scalar z) slot.size) :
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let machine := clightMemorySystem input.program (dispatcher input.program) input.function
    let calls := (Mixed.inputs input dispatcherIds sig forest
      ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ x, calls.Rep () x → ∀ y, machine.Run x y → ∀ b,
        Represents tag fields slot pack y.2 y.1 b ↔ b = result := by
  intro forest machine calls
  have closed := externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
    (runtime := dispatcher input.program) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions input.program (input.identifier :: input.treeHelpers) input.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  have det : ∀ x, calls.Rep () x → machine.Deterministic x :=
    fun _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
      (graph.functional dispatcherIds) member hx.2
  have success : ∀ x, calls.Rep () x → ∃ y, machine.Run x y ∧
      (∀ b, Represents tag fields slot pack y.2 y.1 b ↔ b = result) := by
    rintro x ⟨⟨state, args, allocation, layout, reached, typed, related, casts⟩, hk⟩
    obtain ⟨entry, bound⟩ := typed.bindParams_exists (primitives := Source.Model.prims)
      (Source.Model.enter state)
    obtain ⟨v, last, run, read⟩ := valid.exec (slot := slot) (z := z) layout bound
    have caller := reached.entry.ready dispatcherIds
    have checked := callWith ready header ds valid.safe valid.shape valid.ctor valid.store
      (of_decide_eq_true valid.present) (of_decide_eq_true valid.small) valid.noWords rfl
      (fun _ _ _ _ _ h => h) typed bound run
    obtain ⟨target, final, world, traces, steps, _, _, rel, data, value, _⟩ :=
      checked (fun _ => False) allocation x.memory x.arguments input.function
        (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
        caller.1 ⟨caller.2.1, initial (roots := roots) layout⟩ (by simp) related casts
    obtain ⟨_, returned⟩ := steps.returning_of_callReturn
    refine ⟨(target, final), ?_, ?_⟩
    · exact clightMemorySystem_ends_of_externalCallsSteps closed hk
        (.internal (.calling (continuation := .stop) member
          (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned
    · exact exactly tag fields slot z pack result agree (read.transport rel data.2 value)
  constructor
  · intro a x hx
    obtain ⟨_, run, _⟩ := success x hx
    exact StepSystem.Ends.halts run fun q hq => (det x hx q hq).1
  · intro x hx y hy
    obtain ⟨_, run, decoded⟩ := success x hx
    rw [StepSystem.Run.unique (det x hx) hy run]
    exact decoded

/-- The source and target executions agree on the object and scalar fields
of the returned constructor. The entry world comes from the reached roots. -/
theorem total (input : Input) (ready : input.LineCalleeReady)
    (header : input.header = Config.lp64Facts.header)
    (graph : Mixed.Closed input) (slots : Mixed.Slots) (sig : Mixed.signature input slots)
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (loc : Site) (index tag : Nat) {A : Type u} {S : Type v} {B : Type w}
    (fields : ConstructorFields A) (slot : Slot S) (z : S)
    (pack : A → S → B) (result : B) (agree : pack fields.value z = result)
    (valid : Checked input.declaration.params.toList slots roots input.code loc index tag
      fields.images (slot.scalar z) slot.size) :
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let machine := clightMemorySystem input.program (dispatcher input.program) input.function
    let calls := (Mixed.inputs input dispatcherIds sig forest
      ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ x, calls.Rep () x → ∀ y, machine.Run x y → ∀ b,
        Represents tag fields slot pack y.2 y.1 b ↔ b = result :=
  totalChain input ready header graph slots sig roots arity [] loc tag fields slot z pack
    result agree valid.chain

end CertiLean.EndToEnd.Written
