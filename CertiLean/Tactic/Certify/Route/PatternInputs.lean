/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.TagProgram
public import CertiLean.Simulation.Concrete.Body.ImageEntryReady
import all CertiLean.Tactic.Certify.Route.TagImage
import all CertiLean.Tactic.Certify.Route.ShapedTest
import all CertiLean.Tactic.Certify.Route.FieldSwitch

/-! # Simultaneous caller images for a table of argument patterns

All source observations must hold in one heap. To prove coverage,
place the samples for the arguments together, then recheck every
reference, layout, tag, byte and ownership condition in the combined
image. The actual calls can use any memory meeting the entry contract.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Pattern
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open CertiLean.Runtime (Scalar State Heap)
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)
open Closing Closing.Input

/-- Pick the memory contract from the checked entry theorem. -/
inductive Mode where
  | shaped (ctx : ShapeContext) (fields : ClaimContext)
  | route (need : RouteNeeds)
  | counted

def slots (facts : List Fact) : Mixed.Slots :=
  facts.map fun f => match f with
    | .scalar s => some s
    | .root _ => none

def bind : List (Param .impure) → List Fact → Locals → Locals
  | p :: ps, f :: fs, ctx => bind ps fs (set ctx p.fvarId f)
  | _, _, ctx => ctx

abbrev locals (i : Input) (facts : List Fact) := bind i.declaration.params.toList facts (fun _ => none)

/-- All observations refer to the values bound in the actual argument order. -/
def Matches (heap : Heap) : List Fact → List SourceValue → Prop
  | [], [] => True
  | f :: fs, v :: vs => Holds heap f v ∧ Matches heap fs vs
  | _, _ => False

private theorem prepare {s : State} {ctx ps facts vs}
    (p : Runtime.Primitives) (live : Live ctx s)
    (arity : List.length facts = List.length ps)
    (given : Matches s.heap facts vs) :
    ∃ entry, bindParams (Runtime.model p) ps vs s = some entry ∧
      Live (bind ps facts ctx) entry := by
  induction facts generalizing ps vs s ctx with
  | nil =>
    cases ps <;> cases vs <;> first | contradiction | exact ⟨_, rfl, live⟩
  | cons f fs ih =>
    cases ps <;> cases vs <;> try contradiction
    rename_i x xs v values
    exact ih (live.write x.fvarId v given.1) (Nat.succ.inj arity) given.2

/-- The frame has no dropped or repeated formal arguments. -/
structure Frame (i : Input) (facts : List Fact) : Prop where
  arity : facts.length = i.declaration.params.toList.length
  present : i.declaration.params.toList.all (fun p => !p.type.isVoid) = true
  distinct : (i.declaration.params.toList.map (·.fvarId.name)).Nodup

/-- Scalar slots use a placeholder during placement. Images of the
supported roots have only immediate children. Every candidate image
is validated again after placing all the roots. -/
def sample : List Fact → HeapImage × List ImageValue
  | [] => ([], [])
  | .scalar _ :: fs =>
    let (image, vs) := sample fs
    (image, .tagged 0 :: vs)
  | .root path :: fs =>
    let (image, vs) := sample fs
    let (more, root) := ProjectTest.sample path
    let v := match root with
      | .ref i => ImageValue.ref (image.length + i)
      | .tagged n => .tagged n
    (image ++ more, v :: vs)

def observed (heap : Heap) : List Fact → List ImageValue → Bool
  | [], [] => true
  | .scalar _ :: fs, _ :: vs => observed heap fs vs
  | .root path :: fs, v :: vs =>
    ProjectTest.reads heap path v.source && TagImage.bounded path.layout && observed heap fs vs
  | _, _ => false

private theorem observed_sound {heap facts vs} (ok : observed heap facts vs = true) :
    vs.length = facts.length ∧ Matches heap facts (Mixed.inject (slots facts) (vs.map ImageValue.source)) := by
  induction facts generalizing vs with
  | nil =>
    cases vs <;> first | exact ⟨rfl, trivial⟩ | contradiction
  | cons f fs ih =>
    cases vs with
    | nil => cases f <;> contradiction
    | cons v vs =>
      cases f with
      | scalar s =>
        obtain ⟨len, more⟩ := ih ok
        exact ⟨congrArg Nat.succ len, rfl, more⟩
      | root path =>
        simp only [observed, Bool.and_eq_true] at ok
        obtain ⟨len, more⟩ := ih ok.2
        exact ⟨congrArg Nat.succ len, ok.1, more⟩

def layouts (heap : Heap) (ctx : ShapeContext) (fields : ClaimContext) :
    List (Param .impure) → List SourceValue → Bool
  | [], [] => true
  | p :: ps, v :: vs =>
    (ctx p.fvarId).all (ProjectTest.shaped heap v) &&
      ((fields p.fvarId).all fun pair => ProjectTest.follows heap pair.2 pair.1 v) &&
        layouts heap ctx fields ps vs
  | _, _ => false

private theorem layouts_sound {heap ctx fields ps vs} (ok : layouts heap ctx fields ps vs = true) :
    ParametersShaped ctx heap ps vs ∧ ParametersClaimed fields heap ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> first | exact ⟨trivial, trivial⟩ | contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [layouts, Bool.and_eq_true, Option.all_eq_true, List.all_eq_true] at ok
      obtain ⟨shape, claimed⟩ := ih ok.2
      exact ⟨⟨fun _ eq => ProjectTest.holds (ok.1.1 _ eq), shape⟩,
        fun _ _ mem => ProjectTest.claims (ok.1.2 _ mem), claimed⟩

/-- Check layout claims or, for the counted claim, the absence of
unboxed operands and uniqueness of the complete ownership graph. -/
def extra (ps : List (Param .impure)) (facts : List Fact) (image : HeapImage)
    (roots : List ImageValue) : Mode → Bool
  | .shaped ctx fields =>
    layouts image.source.heap ctx fields ps (Mixed.inject (slots facts) (roots.map ImageValue.source))
  | .route _ => true
  | .counted =>
    facts.all (fun f => f matches .root _) &&
      (List.range image.length).all fun i =>
        decide (Runtime.ownedAddressCount i
          ((image.flatMap (·.objectFields) ++ roots).map ImageValue.source) ≤ 1)

def valid (i : Input) (mode : Mode) (facts : List Fact) : Bool :=
  let (image, roots) := sample facts
  TagImage.validImage 0 image && roots.all (TagImage.validValue image.length) &&
    observed image.source.heap facts roots && extra i.declaration.params.toList facts image roots mode

private theorem noScalars {facts : List Fact} (h : facts.all (fun f => f matches .root _) = true)
    (vs : List SourceValue) : Mixed.inject (slots facts) vs = vs := by
  induction facts generalizing vs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases f with
    | scalar => cases h.1
    | root path =>
      cases vs with
      | nil => rfl
      | cons v vs => exact congrArg (List.cons v) (ih h.2 vs)

/-- The entry premises required specifically by the counted route. -/
def Counted (s : State) (vs : List SourceValue) : Prop :=
  Runtime.ArgumentsReady vs s ∧ ConstructorsTagged (Source.Model.enter s) ∧
    ∀ v ∈ vs, ObjectTagDiscriminant (Source.Model.enter s) v

private theorem counted_image (input : ImageArguments)
    (small : TagImage.Small input.image)
    (fits : ∀ n, ImageValue.tagged n ∈ input.values → n < UInt32.size)
    (unshared : ImageUnshared input.image input.values) :
    Counted input.image.source input.sources := by
  let empty : ImageArguments := ⟨input.image, [], input.wellFormed, by simp⟩
  refine ⟨input.argumentsReady unshared rfl rfl,
    ConstructorsTagged.of_imageArguments (params := []) (primitives := Source.Model.prims)
      empty (by simp [empty]) small rfl, ?_⟩
  intro v mem
  obtain ⟨root, h, rfl⟩ := List.mem_map.mp mem
  cases root with
  | tagged n => exact .tagged n (fits _ h)
  | ref a =>
    have wf := input.valuesWellFormed _ h
    obtain ⟨obj, get⟩ := Option.isSome_iff_exists.mp
      ((HeapImage.source_invariant input.wellFormed).1 a |>.mp wf)
    obtain ⟨_, fields, words, bytes, data, _⟩ :=
      (HeapImage.source_invariant input.wellFormed).2 a obj get
    exact .heap a obj get fields words bytes data


/-- Requirements on the common source heap. -/
def SourceReady (ps : List (Param .impure)) (s : State) (vs : List SourceValue) : Mode → Prop
  | .shaped ctx fields =>
    ParametersShaped ctx s.heap ps vs ∧ ParametersClaimed fields s.heap ps vs
  | .route _ => True
  | .counted => Counted s vs

/-- Requirements on the caller's concrete memory for the selected refinement. -/
def MemoryReady (i : Input) (reserved : Block → Prop) (a : BlockAllocation)
    (s : State) (m : Memory.State) : Mode → Prop
  | .shaped .. =>
    AllocationStateRelation Field.ids reserved a s m ∧ ScalarHeapReady a s m ∧
      ∀ block, reserved block → m.validBlock block
  | .route need =>
    BuiltMemory need (fun _ => .undefined) i.program (fun _ _ _ => True) reserved a s m
  | .counted =>
    AllocationStateRelation Field.ids reserved a s m ∧ CountsReady 0 a s m ∧
      ∀ block, reserved block → m.validBlock block

def Rep (i : Input) (mode : Mode) (facts : List Fact)
    (call : ClightCall i.program i.treeRuntime) : Prop :=
  ∃ (s : State) (vs : List SourceValue), ∃ reserved a,
    Matches s.heap facts vs ∧ ParametersTyped i.declaration.params.toList vs ∧
    SourceReady i.declaration.params.toList s vs mode ∧ MemoryReady i reserved a s call.memory mode ∧
    a.ArgumentsRelation vs call.arguments ∧
    ArgumentsCasted i.program i.treeRuntime call.memory (i.function.parameters.map Prod.snd)
      call.arguments

variable {i : Input} {mode : Mode} {facts : List Fact}

/-- Supply any whole image, including shared cells when permitted by
the underlying claim. The scalar slots replace their object placeholders. -/
theorem Frame.of_image (frame : Frame i facts) (sig : Mixed.signature i (slots facts))
    (input : ImageArguments) (initial : Memory.State)
    (size : input.values.length = facts.length)
    (seen : Matches input.image.source.heap facts (Mixed.inject (slots facts) input.sources))
    (ready : SourceReady i.declaration.params.toList input.image.source
      (Mixed.inject (slots facts) input.sources) mode) :
    ∃ args, Rep i mode facts ⟨args, (input.image.target initial).1, .stop⟩ := by
  let m := (input.image.target initial).1
  obtain ⟨a, boundary, scalar, values, _⟩ :=
    HeapBoundary.of_heapImage Field.ids input.image input.wellFormed initial
      (headroom := 0) (by decide)
  obtain ⟨typed, args, related, cast⟩ := sig.arguments (program := i.program)
    (runtime := i.treeRuntime) (memory := m) (allocation := a) (args := input.sources)
    (by simp [ImageArguments.sources, size, frame.arity]) (by
      intro v h
      obtain ⟨w, mem, rfl⟩ := List.mem_map.mp h
      exact ⟨by cases w <;> trivial, _, values w (input.valuesWellFormed w mem)⟩)
  rw [nonvoidEntries_of_nonvoid (by
    intro p mem
    simpa using List.all_eq_true.mp frame.present p mem)] at related
  refine ⟨args, input.image.source, _, LocalBlock HeapImage.noLocals, a, seen, typed, ready, ?_, related, cast⟩
  cases mode with
  | shaped => exact ⟨boundary.relation, scalar, by rintro _ ⟨_, _, h⟩; contradiction⟩
  | counted => exact ⟨boundary.relation, boundary.counts, by rintro _ ⟨_, _, h⟩; contradiction⟩
  | route need =>
    exact ⟨HeapBoundary.imageHeld (inputs := input) (initial := initial)
      boundary scalar need _ _, trivial⟩

theorem witness (frame : Frame i facts) (sig : Mixed.signature i (slots facts))
    (ok : valid i mode facts = true) :
    ∃ call, Rep i mode facts call := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨graph, values⟩, seen⟩, allowed⟩ := ok
  obtain ⟨complete, small⟩ := TagImage.imageOk graph
  obtain ⟨size, observed⟩ := observed_sound seen
  let input : ImageArguments :=
    ⟨_, _, complete, fun v mem => (TagImage.valueOk (values v mem)).1⟩
  have ready : SourceReady i.declaration.params.toList input.image.source
      (Mixed.inject (slots facts) input.sources) mode := by
    cases mode with
    | shaped => exact layouts_sound allowed
    | route => trivial
    | counted =>
      obtain ⟨objects, unique⟩ := Bool.and_eq_true_iff.mp allowed
      rw [noScalars objects]
      refine counted_image input small ?_ ?_
      · exact fun n mem => (TagImage.valueOk (values _ mem)).2 n rfl
      · intro n lt
        exact of_decide_eq_true (List.all_eq_true.mp unique n (List.mem_range.mpr lt))
  obtain ⟨_, represented⟩ := frame.of_image sig input Memory.empty size observed ready
  exact ⟨_, represented⟩

noncomputable def inputs (i : Input) (mode : Mode) (facts : List Fact)
    (frame : Frame i facts) (sig : Mixed.signature i (slots facts))
    (ok : valid i mode facts = true) : Inputs Unit (ClightCall i.program i.treeRuntime) where
  Rep _ := Rep i mode facts
  covers _ := witness frame sig ok

/-- The exact bindings and selected branches of the recorded code. -/
theorem Frame.executes (frame : Frame i facts)
    {result : Scalar} {fuel : Nat} (code : check result fuel (locals i facts) i.code)
    {s : State} {vs : List SourceValue} (seen : Matches s.heap facts vs)
    (p : Runtime.Primitives) (lit : p.literal = Runtime.LiteralEvaluation RuntimeLimits.lean64)
    (unbox : p.unbox = Runtime.UnboxEvaluation .little) :
    ∃ first final, bindParams (Runtime.model p) i.declaration.params.toList vs
        (Source.Model.enter s) = some first ∧
      Exec (Runtime.model p) .empty first i.code (.returned (.scalar result) final) := by
  obtain ⟨first, bound, live⟩ := prepare (s := Source.Model.enter s)
    (ctx := fun _ => none) p (by simp [Live]) frame.arity seen
  obtain ⟨final, ran⟩ := run (p := p) lit unbox live code
  exact ⟨first, final, bound, ran⟩

end CertiLean.EndToEnd.Pattern
