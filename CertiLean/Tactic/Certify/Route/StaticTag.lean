/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.StaticTag
public import CertiLean.Simulation.Claim.ImageList
public import CertiLean.Tactic.Certify.Route.MixedTrees
public import CertiLean.Tactic.Certify.Route.TagImage

/-! # Constructor observations and static data in one memory

An arbitrary well-formed constructor image can be placed after the globals
of the emitted program. Only the tag is observed. At the end of the call
the exact value in the selected slot still represents the decoded graph.
-/

@[expose] public section
namespace CertiLean.EmitC.StaticTag
open Lean Compiler.LCNF
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open EndToEnd Closing Source.Claim GeneratedMain RuntimeRefinement
open CompCert.V318.Concrete.Global ToClight
local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- Placing a complete image gives the tag observation, including for
shared objects and arbitrary unobserved field contents. -/
theorem observes_image {image : HeapImage} (well : image.WellFormed)
    {v : ImageValue} (root : v.WellFormed image.length) {b : UInt8}
    (tag : TagImage.tag? image.source.heap v.source = some b.toNat)
    (initial : Memory.State) :
    Observes (image.target initial).1 b (v.target (image.target initial).2) := by
  cases v with
  | tagged n =>
    change some n = some b.toNat at tag
    obtain rfl := Option.some.inj tag
    exact .immediate
  | ref a =>
    obtain ⟨allocation, relation, values⟩ :=
      HeapImage.exists_stateRelation ids image well initial
    have target := (EmbeddedValueRelation.heap_iff.mp (values (.ref a) root)).2
    obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp ((HeapImage.source_invariant well).1 a |>.mp root)
    obtain ⟨_, fields, words, bytes, payload, _⟩ := (HeapImage.source_invariant well).2 a o found
    have layout := (relation.constructors a o fields words bytes found payload).layout
    have same : o.header.tag = b.toNat := by
      simpa [TagImage.tag?, ImageValue.source, found] using tag
    rw [target]
    exact .heap layout.validBlock (same ▸ layout.tagRead)

/-- The witness is a full constructor image placed in the initialized
program. Execution also covers any other call with the same tag read. -/
noncomputable def inputs (i : Input) (initial : Memory.State) (b : UInt8)
    (info : CtorInfo) (ok : TagImage.valid (.last info) = true)
    (same : info.cidx = b.toNat) : Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ call := initial.PreservesExistingBlocks call.memory ∧
    ∃ arg, call.arguments = [arg] ∧ Observes call.memory b arg
  covers _ := by
    have placed := TagImage.witness [] ok
    have tag := beq_iff_eq.mp placed.read
    rw [same] at tag
    exact ⟨⟨_, _, .stop⟩, HeapImage.preservesExistingBlocks_target _ initial, _, rfl,
      observes_image placed.complete placed.root tag initial⟩

/-- A caller may place any well-formed image above the program globals.
The very pointer or immediate for its root is accepted as the input. -/
theorem inputs_of_image (i : Input) (initial : Memory.State) (b : UInt8)
    (info : CtorInfo) (ok : TagImage.valid (.last info) = true)
    (same : info.cidx = b.toNat)
    {image : HeapImage} (well : image.WellFormed)
    {v : ImageValue} (root : v.WellFormed image.length)
    (tag : TagImage.tag? image.source.heap v.source = some b.toNat) :
    (inputs i initial b info ok same).Rep ()
      ⟨[v.target (image.target initial).2], (image.target initial).1, .stop⟩ :=
  ⟨HeapImage.preservesExistingBlocks_target _ initial, _, rfl,
    observes_image well root tag initial⟩

/-- Every matching caller gets the value read from this global in the
actual program, still representing the source result in the final memory. -/
def Computes {A : Type} (i : Input) (b : UInt8) (info : CtorInfo)
    (ok : TagImage.valid (.last info) = true) (same : info.cidx = b.toNat)
    (name : String) (graph : GroundValue) (decode : Cached.Decoder A) (value : A) : Prop :=
  ∃ initial block word, initialMemory i.program.input = some initial ∧
    (ofProgram i.program.input).findSymbol (LP64ClightContext.sourceIdentifier name) = some block ∧
    initial.load .int64 block 0 = some word ∧
    GroundRepresents initial (ofProgram i.program.input) word graph ∧
    TotalCorrect (clightMemorySystem i.program i.treeRuntime i.function)
      ((inputs i initial b info ok same).atCalls fun _ _ h => h)
      ((GroundSwitch.output i initial word graph decode).outputs i.program i.treeRuntime)
      (fun _ => value)

/-- The entry and its internal helpers form a closed graph with
functional external calls at the generated runtime. -/
theorem Checked.computes {i : Input} {l : Layout} {b : UInt8} {name : String}
    (checked : Checked i l b name) (calls : Mixed.Closed i)
    (info : CtorInfo) (ok : TagImage.valid (.last info) = true)
    (same : info.cidx = b.toNat)
    (indices : List Nat) (fuel : Nat) (graph : GroundValue)
    (read : pointerGroundValue?
      (indices.filterMap (i.programCertificate.surfaceUnit.items[·]?)) fuel name = some graph)
    {A : Type} (decode : Cached.Decoder A) (value : A)
    (agree : decode.run (Cached.groundView graph) = some value) :
    Computes i b info ok same name graph decode value := by
  obtain ⟨memory, initial⟩ := i.initialMemory_exists
  obtain ⟨block, word, symbol, field, placed⟩ :=
    i.programCertificate.pointerGroundValue?_represents initial
      (fun _ inside => mem_of_mem_filterMap_getElem? inside) read
  have valid := initialMemory_findSymbol_validBlock i.programCertificate.definitionNamesNodup
    initial symbol
  have wordOk : Partial.Word word := by cases placed <;> trivial
  refine ⟨_, _, _, initial, symbol, field, placed, ?_⟩
  have closed := externalCallsClosed_of_callsClosedCheck i.programCertificate.definitionNamesNodup
    (runtime := i.treeRuntime) (callsClosedCheck_of_key calls.closed)
  have member : DefinedFunctions i.program (i.identifier :: i.treeHelpers) i.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey calls.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed
      (calls.functional ids) member hx.2) ?_
  rintro _ call ⟨⟨prior, arg, args, observed⟩, hk⟩
  obtain ⟨final, tr, keep, run⟩ := checked.executes i.treeRuntime
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar observed symbol (prior.validBlock valid)
    ((prior.load valid .int64 0).symm.trans field) wordOk
  have both := prior.trans keep
  exact ⟨(word, final), clightMemorySystem_ends_of_externalCallsSteps closed hk
    (.internal (.calling (continuation := .stop) member
      (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) (args.symm ▸ run),
    rfl, both, GroundLoad.preserves both placed, agree⟩

end CertiLean.EmitC.StaticTag
