/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Forward
public import CertiLean.Tactic.Certify.Route.GeneratedTrees
import all Init.Data.String.Pattern.Memcmp
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.TakeDrop

/-! # Total correctness of construction and projection on represented trees -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input.TreeCheck
open Lean Lean.Compiler.LCNF CompCert.V318 Concrete Concrete.Runtime EmitC Source.Claim
variable {input : Input} (graph : TreeCheck input)

/-- The graph properties needed for execution on tree inputs.
An external can be absent from the runtime when the certified execution
avoids that edge. Functionality alone does not establish a run. -/
structure Sound (input : Input) (ids : ProjectionHeaderClight.Identifiers) : Prop where
  signature : treeParameters input.declaration.params.toList
    (input.function.parameters.map Prod.snd) = true
  entry : lookupKey input.identifier.toNat input.program.input.definitions =
    some (.function (.internal input.function))
  closed : callsClosedCheckKey input.program (input.identifier :: input.treeHelpers) = true
  functional : ClightSemantics.ExternalsFunctional
    (clightModel input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
    (CalledExternals input.program (input.identifier :: input.treeHelpers))

/-- Ordinary trees have the required properties at every projection header. -/
theorem sound (graph : TreeCheck input) (ids : ProjectionHeaderClight.Identifiers) :
    Sound input ids :=
  ⟨graph.signature, graph.entry, graph.closed, graph.functionalAt ids⟩

/-- The literal header includes a big-number fallback in its call graph
even for closed immediate naturals. Its descriptor is the actual LP64 one. -/
def literalSlow : List Clight.ExternalFunction :=
  match LiteralInlineClight.bigUSizeToNatFundef LP64ClightContext.context with
  | .external e _ _ _ => [e]
  | _ => []

/-- Verify the whole graph, including the slow edge. A terminating run must
still be constructed separately, so this adds no big-number contract. -/
theorem literalGraph (input : Input)
    (signature : treeParameters input.declaration.params.toList
      (input.function.parameters.map Prod.snd) = true)
    (entry : lookupKey input.identifier.toNat input.program.input.definitions =
      some (.function (.internal input.function)))
    (closed : callsClosedCheckKey input.program (input.identifier :: input.treeHelpers) = true)
    (checked : calledExternalsCheckKey input.program (input.identifier :: input.treeHelpers)
      (GeneratedRuntime.functions ++ literalSlow) = true) :
    Sound input dispatcherIds := by
  refine ⟨signature, entry, closed, ?_⟩
  intro e _ _ _ _ _ _ _ _ called left right
  have member := mem_of_calledExternalsCheck (calledExternalsCheck_of_key checked) called
  rcases List.mem_append.mp member with allowed | slow
  · exact (GeneratedRuntime.oneResult input.program dispatcherIds).externalsFunctional
      input.program (fun f => f ∈ GeneratedRuntime.functions) allowed left right
  · have valid : literalSlow.all bignumExternal = true := by decide +kernel
    exact externalsFunctional_dispatcher_bignum input.program input.program
      (bignumExternal_of_eq_true (List.all_eq_true.mp valid e slow)) left right

/-- Termination and exact readback for each argument forest. -/
theorem Sound.totalOfImage {ids : ProjectionHeaderClight.Identifiers}
    (graph : Sound input ids) {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    {A B : Type} (inputs : A → Forest)
    (arity : ∀ a, (inputs a).trees.length = input.declaration.params.toList.length)
    (encoding : Encoding B) (f : A → B)
    (computed : ∀ a, ImageProof p input.declaration.params.toList
      (inputs a) input.code (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem input.program
        (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) input.function)
      ((runs.treeInputs (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
        input.emptyInitialWorld graph.signature (fun _ => .undefined)
        (fun a => (inputs a).trees)
        arity
        (fun a => (inputs a).builds _ _)).atCalls fun _ _ h => h)
      ((MemRep.image ids encoding).outputs input.program
        (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)) f := by
  refine CountedReachedRuns.totalCorrect_of_trees runs
    _ input.emptyInitialWorld graph.signature _ _ _ _
    (fun _ _ => Concrete.Runtime.Interface.IncludedOn.refl _ _)
    (fun _ _ => externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key graph.closed))
    (externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key graph.closed))
    graph.functional
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
    (image_transports _ encoding) ?_
  intro a state args entry layout _ bound
  exact (computed a).exec layout bound

/-- Direct refinements use the same checked tree arguments as counted bodies,
with the identifiers of the dispatcher. -/
theorem totalOfImage
    {ids : ProjectionHeaderClight.Identifiers} {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    {A B : Type} (inputs : A → Forest)
    (arity : ∀ a, (inputs a).trees.length = input.declaration.params.toList.length)
    (encoding : Encoding B) (f : A → B)
    (computed : ∀ a, ImageProof p input.declaration.params.toList
      (inputs a) input.code (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem input.program
        (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) input.function)
      ((runs.treeInputs (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
        input.emptyInitialWorld graph.signature (fun _ => .undefined)
        (fun a => (inputs a).trees)
        arity
        (fun a => (inputs a).builds _ _)).atCalls fun _ _ h => h)
      ((MemRep.image ids encoding).outputs input.program
        (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)) f := by
  exact (graph.sound ids).totalOfImage runs inputs arity encoding f computed

universe u v

/-- The image of one returned object, before interpreting its fields. -/
def fixedImage (i : Image) : Encoding Unit where
  image _ := i
  functional := by intros; rfl

/-- A concrete call interface for a checked argument forest. -/
noncomputable def Sound.forest {ids : ProjectionHeaderClight.Identifiers}
    (graph : Sound input ids) {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    (args : Forest) (arity : args.trees.length = input.declaration.params.toList.length) :=
  (runs.treeInputs (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
    input.emptyInitialWorld graph.signature (fun _ => .undefined)
    (fun _ : Unit => args.trees)
    (fun _ => arity)
    (fun _ => args.builds _ _)).atCalls fun _ _ h => h

/-- The checked ABI supplies an actual call for every well-formed forest. -/
noncomputable def forest (graph : TreeCheck input)
    {ids : ProjectionHeaderClight.Identifiers} {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    (args : Forest) (arity : args.trees.length = input.declaration.params.toList.length) :=
  (graph.sound ids).forest runs args arity

/-- The call terminates on every represented argument forest and exactly
the original Lean result is represented by the fresh object in final memory. -/
theorem constructOfRuns (graph : Sound input dispatcherIds)
    {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program (fun _ _ => dispatcher input.program) dispatcherIds p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    (literals : Bool)
    (literal : if literals then
        p.literal = CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 else True)
    (args : List Image) (arity : args.length = input.declaration.params.toList.length)
    (fit : ∀ i ∈ args, i.Fits)
    {A : Type u} {B : Type v} (fields : ConstructorFields A) (tag : Nat) (pack : A → B)
    (result : B) (agree : pack fields.value = result)
    (computed : constructorResult? literals input.declaration.params.toList args input.code =
      some (.ctor tag fields.images)) :
    let machine := clightMemorySystem input.program (dispatcher input.program) input.function
    let calls := graph.forest runs (.images args fit)
      ((List.length_map ..).trans arity)
    Terminates machine calls ∧
      ∀ x, calls.Rep () x → ∀ y, machine.Run x y → ∀ b,
        fields.represents tag pack y.2 y.1 b ↔ b = result := by
  have total := graph.totalOfImage runs
    (fun _ : Unit => .images args fit) (fun _ => (List.length_map ..).trans arity)
    (fixedImage (.ctor tag fields.images)) id (fun _ => by
      cases literals
      · exact .construct computed
      · exact .immediate literal computed)
  refine ⟨total.2, ?_⟩
  intro x hx y hy b
  obtain ⟨d, held⟩ := total.1 () x hx y hy
  exact fields.exactly tag pack result agree (depth := d) held b

/-- A direct call supplies its own reached executions. -/
theorem construct (graph : TreeCheck input)
    (refines : CallRefines input.program input.function input.declaration input.code)
    (args : List Image) (arity : args.length = input.declaration.params.toList.length)
    (fit : ∀ i ∈ args, i.Fits)
    {A : Type u} {B : Type v} (fields : ConstructorFields A) (tag : Nat) (pack : A → B)
    (result : B) (agree : pack fields.value = result)
    (computed : constructed? input.declaration.params.toList args input.code =
      some (.ctor tag fields.images)) :
    let machine := clightMemorySystem input.program (dispatcher input.program) input.function
    let calls := graph.forest (ModuleCallRefinesAt.reachedRuns refines) (.images args fit)
      ((List.length_map ..).trans arity)
    Terminates machine calls ∧
      ∀ x, calls.Rep () x → ∀ y, machine.Run x y → ∀ b,
        fields.represents tag pack y.2 y.1 b ↔ b = result := by
  exact constructOfRuns (graph.sound _) (ModuleCallRefinesAt.reachedRuns refines)
    false trivial args arity fit fields tag pack result agree computed

/-- Reading the projected value after a call agrees with the corresponding
field of the original input, independently of the other fields. -/
theorem project (graph : TreeCheck input)
    {ids : ProjectionHeaderClight.Identifiers} {p : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    (args : Forest) (arity : args.trees.length = input.declaration.params.toList.length)
    {A : Type u} {a : A} (field : ObjectArgument a)
    (result : A) (agree : a = result)
    (computed : ImageProof p input.declaration.params.toList args input.code field.image) :
    let machine := clightMemorySystem input.program
        (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) input.function
    let calls := graph.forest runs args arity
    Terminates machine calls ∧
      ∀ x, calls.Rep () x → ∀ y, machine.Run x y → ∀ b,
        (∃ n i, Image.Holds ids n y.2 i y.1 ∧ field.rep b i) ↔ b = result := by
  have total := graph.totalOfImage runs (fun _ : Unit => args) (fun _ => arity)
    (fixedImage field.image) id (fun _ => computed)
  refine ⟨total.2, ?_⟩
  intro x hx y hy b
  obtain ⟨d, held⟩ := total.1 () x hx y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (field.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ field.given⟩

end CertiLean.EndToEnd.Closing.Input.TreeCheck
