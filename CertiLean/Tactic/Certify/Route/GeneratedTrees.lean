/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Runtime.DispatcherExternals
public import CertiLean.EndToEnd.Closing.RetainedRoute
public import CertiLean.Tactic.Certify.Route.Claim

/-!
# Total correctness for tree arguments at the generated runtime

A counted certificate with no extra contracts supplies a Clight run once the
source body is known to terminate. `TreeCheck` records the ABI check, the entry
lookup, the closed call graph and the allowed external calls. The runtime
determines each of these calls. `TreeCheck.total` combines those checks with
source execution for every input represented as a forest of constructor images.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CompCert.V318 Concrete Concrete.Runtime EmitC Source.Claim

/-- An empty contract table adds no external call, even at a different entry heap. -/
theorem headerRouteBaseAt_empty_includedOn (program : CheckedProgram) (ghost : MpzGhost)
    (E : Clight.ExternalFunction → Prop) :
    (headerRouteBaseAt [] .none program ghost).IncludedOn E
      (GeneratedRuntime Concrete.Runtime.Interface.empty program
        Program.GeneratedMainInlineHeader.identifiers.projection) := by
  refine ⟨(GeneratedRuntime Concrete.Runtime.Interface.empty program _).externalCall, rfl, ?_⟩
  rintro external arguments memory trace result final _ (call | call)
  · exact call
  · obtain ⟨found, -⟩ := call
    contradiction

namespace Closing.Input

/-- The closed part of the runtime used by the compiler's generated program. -/
noncomputable abbrev treeRuntime (input : Input) :=
  GeneratedRuntime Concrete.Runtime.Interface.empty input.program
    Program.GeneratedMainInlineHeader.identifiers.projection

/-- The counted certificate at its least runtime, with no extra contracts. -/
abbrev TreeRuns (input : Input) (p : CertiLean.Runtime.Primitives) : Prop :=
  CountedReachedRuns input.program
    (fun entry heap => headerRouteBaseAt [] .none input.program (MpzGhost.withMalloc entry heap).headed)
    Program.GeneratedMainInlineHeader.identifiers.projection p
    (nonvoidEntries input.declaration.params.toList) input.function input.declaration input.code

/-- Explore direct calls from a frontier, visiting each internal function once.
The list is only a candidate. The two closure checks below verify every edge,
including recursive edges back to a visited function. -/
def treeCallees (program : CheckedProgram)
    (seen next : List Clight.Ident) (fuel : Nat) : List Clight.Ident :=
  match fuel, next with
  | 0, _ | _, [] => seen
  | k + 1, _ =>
    let fresh := (calleesOfKey program next).foldl (init := []) fun acc i =>
      if containsKey i.toNat seen || containsKey i.toNat acc then acc
      else match lookupKey i.toNat program.input.definitions with
        | some (.function (.internal _)) => i :: acc
        | _ => acc
    treeCallees program (seen ++ fresh) fresh k

/-- Compute the entry's internal helpers. The number of definitions bounds
the number of expansions that can discover a new internal function. -/
noncomputable def treeHelpers (input : Input) :=
  (treeCallees input.program [input.identifier] [input.identifier]
    input.program.input.definitions.length).tail

/-- The entry and helpers form a closed graph. All its external calls have a
functional interpretation supplied by the generated runtime itself. -/
structure TreeCheck (input : Input) : Prop where
  signature : treeParameters input.declaration.params.toList
    (input.function.parameters.map Prod.snd) = true
  entry : lookupKey input.identifier.toNat input.program.input.definitions =
    some (.function (.internal input.function))
  closed : callsClosedCheckKey input.program (input.identifier :: input.treeHelpers) = true
  checked : calledExternalsCheckKey input.program (input.identifier :: input.treeHelpers)
    dispatcherExternals = true

namespace TreeCheck

variable {input : Input} (graph : TreeCheck input) {p : CertiLean.Runtime.Primitives}
  (runs : TreeRuns input p) {A B : Type} (images : A → List Image)
  (arity : ∀ a, (images a).length = input.declaration.params.toList.length)
  (valid : ∀ a, ∃ n, ∀ i ∈ images a, i.Buildable n)

include graph in
/-- Restrict the runtime's functionality theorem to the external calls of this graph. -/
theorem functionalAt (ids : ProjectionHeaderClight.Identifiers) :
    ClightSemantics.ExternalsFunctional
      (clightModel input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
      (CalledExternals input.program (input.identifier :: input.treeHelpers)) := by
  intro external _ _ _ _ _ _ _ _ h left right
  have func : ClightSemantics.ExternalsFunctional
      (clightModel input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
      (fun e => GeneratedRuntime.Payload e ∨ ReleaseExternal e) :=
    externalsFunctional_generated_payloadRelease _ _ _
  exact func (payloadRelease_of_mem_dispatcherExternals _ (mem_of_calledExternalsCheck
    (calledExternalsCheck_of_key graph.checked) h)) left right


include graph in
/-- Specialize the graph to the inline header identifiers. -/
theorem functional :
    ClightSemantics.ExternalsFunctional (clightModel input.program input.treeRuntime)
      (CalledExternals input.program (input.identifier :: input.treeHelpers)) :=
  graph.functionalAt _

/-- Every source input has an actual reached memory and cast argument list.
All such calls belong to the input representation. -/
noncomputable def inputs :=
  (CountedReachedRuns.treeInputs runs input.treeRuntime input.emptyInitialWorld graph.signature
    (fun _ => .undefined) (fun a => (images a).map Image.tree)
    (fun a => (List.length_map ..).trans (arity a)) (imageTrees_build images valid)).atCalls
    (fun _ _ h => h)

/-- A terminating execution of the emitted LCNF with the right image gives
total correctness of its C function for every represented input and memory. -/
theorem total (encoding : Encoding B) (f : A → B)
    (source : ∀ a state args entry,
      InitialLayout input.program ((images a).map Image.tree) state args →
      ParametersTyped input.declaration.params.toList args →
      bindParams (CertiLean.Runtime.model p) input.declaration.params.toList args
        (Source.Model.enter state) = some entry →
      ∃ result bodyState, Exec (CertiLean.Runtime.model p) .empty entry input.code
        (.returned result bodyState) ∧
        (Represent.image encoding).holds (Source.Model.leave state bodyState) (f a) result) :
    TotalCorrect (clightMemorySystem input.program input.treeRuntime input.function)
      (graph.inputs runs images arity valid)
      ((MemRep.image Program.GeneratedMainInlineHeader.identifiers.projection encoding).outputs
        input.program input.treeRuntime) f := by
  exact CountedReachedRuns.totalCorrect_of_trees runs input.treeRuntime input.emptyInitialWorld graph.signature
    _ _ _ _ (fun _ _ => headerRouteBaseAt_empty_includedOn _ _ _)
    (fun _ _ => externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key graph.closed))
    (externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key graph.closed))
    graph.functional ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
    (image_transports _ encoding) source

end TreeCheck

end Closing.Input

end CertiLean.EndToEnd
