/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.Constructor
public import CertiLean.EndToEnd.CalleeEntry
public import CertiLean.EndToEnd.Entry
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.Contract.Runtime.DispatcherExternals
import all CertiLean.EndToEnd.Claim.Focus

/-! # Tree calls with unboxed scalar arguments

A mixed signature keeps each object root and replaces the placeholders
for unboxed values by their actual scalar arguments. This changes neither
the initial allocation nor the addresses of any fields.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Mixed
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight CertiLean.Source.Claim
open Closing Closing.Input

/-- One entry per LCNF parameter. Scalars are supplied by the caller. -/
abbrev Slots := List (Option CertiLean.Runtime.Scalar)

/-- Replace exactly the scalar slots, preserving all object roots. -/
def inject : Slots → List SourceValue → List SourceValue
  | some s :: rest, _ :: vs => .scalar s :: inject rest vs
  | none :: rest, v :: vs => v :: inject rest vs
  | _, vs => vs

/-- The chosen source scalar and its physical representation must match
both signatures. Object slots can be erased or passed as pointers. -/
inductive Matches : List (Param .impure) → List Clight.CType → Slots → Prop
  | nil : Matches [] [] []
  | scalar {p : Param .impure} {ps ts slots} (s : CertiLean.Runtime.Scalar) (type : p.type = s.impureType)
      (present : p.type.isVoid = false) (tail : Matches ps ts slots) :
      Matches (p :: ps) (scalarCType s :: ts) (some s :: slots)
  | pointer {p : Param .impure} {ps ts slots pointee attr} (obj : Direct.isObjectType p.type = true)
      (present : p.type.isVoid = false) (tail : Matches ps ts slots) :
      Matches (p :: ps) (.pointer pointee attr :: ts) (none :: slots)
  | erased {p : Param .impure} {ps ts slots} (obj : Direct.isObjectType p.type = true)
      (void : p.type.isVoid = true) (tail : Matches ps ts slots) :
      Matches (p :: ps) ts (none :: slots)

private theorem objectType {v : SourceValue} {ty : Lean.Expr}
    (obj : v.IsObject) (tyObj : Direct.isObjectType ty = true) :
    GeneratedValueType v ty := by
  have sends := Direct.ofImpureType_of_isObjectType _ tyObj
  cases v with
  | tagged _ => exact .tagged _ _ sends
  | heap _ => exact .heap _ _ sends
  | scalar _ => contradiction

/-- Build typed, cast input words in the world that allocated the object roots. -/
theorem Matches.arguments {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {allocation : BlockAllocation} {memory : Memory.State}
    {ps : List (Param .impure)} {types : List Clight.CType} {args : List SourceValue}
    {slots : Slots} (sig : Matches ps types slots)
    (arity : args.length = ps.length)
    (roots : ∀ value ∈ args, value.IsObject ∧ ∃ target, allocation.ValueRelation value target) :
    ParametersTyped ps (inject slots args) ∧
      ∃ targets, allocation.ArgumentsRelation (nonvoidEntries ps (inject slots args)) targets ∧
        ArgumentsCasted program runtime memory types targets := by
  induction sig generalizing args with
  | nil =>
    cases args with
    | nil => exact ⟨.nil, [], .nil, .nil⟩
    | cons => contradiction
  | scalar s type present tail ih =>
    cases args with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨more, targets, related, casts⟩ :=
        ih (Nat.succ.inj arity) (fun x h => roots x (List.mem_cons_of_mem v h))
      refine ⟨.cons (by rw [type]; exact .scalar s) more, scalarValue s :: targets, ?_,
        .cons (Scalar.cast_canonical (Memory.scalarContext program.composites)
          (memory := memory) (scalarValue_canonical s)) casts⟩
      simpa [inject, nonvoidEntries, presentEntries, present] using
        BlockAllocation.ArgumentsRelation.cons ⟨valueRelation_scalarValue _ s, trivial⟩ related
  | pointer obj present tail ih =>
    cases args with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨valid, target, hit⟩ := roots v List.mem_cons_self
      obtain ⟨more, targets, related, casts⟩ :=
        ih (Nat.succ.inj arity) (fun x h => roots x (List.mem_cons_of_mem v h))
      refine ⟨.cons (objectType valid obj) more, target :: targets, ?_, .cons ?_ casts⟩
      · simpa [inject, nonvoidEntries, presentEntries, present] using
          BlockAllocation.ArgumentsRelation.cons hit related
      · cases hit.representation <;> first | rfl | cases valid
  | erased obj void tail ih =>
    cases args with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨more, targets, related, casts⟩ :=
        ih (Nat.succ.inj arity) (fun x h => roots x (List.mem_cons_of_mem v h))
      exact ⟨.cons (objectType (roots v List.mem_cons_self).1 obj) more, targets,
        by simpa [inject, nonvoidEntries, presentEntries, void], casts⟩

/-- The scalar mask checked against this exact declaration and function. -/
abbrev signature (input : Input) (slots : Slots) :=
  Matches input.declaration.params.toList (input.function.parameters.map Prod.snd) slots

variable {input : Input} {slots : Slots} {ids : ProjectionHeaderClight.Identifiers}
  {p : CertiLean.Runtime.Primitives}

/-- Install the object forest first, then add the typed scalar arguments.
Every input in the representation is covered by a real reached memory. -/
noncomputable def inputs (input : Input) (ids : ProjectionHeaderClight.Identifiers)
    {slots : Slots} (sig : Matches input.declaration.params.toList
      (input.function.parameters.map Prod.snd) slots)
    (forest : Forest) (arity : forest.trees.length = input.declaration.params.toList.length) :
    Inputs Unit (ClightCall input.program
      (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)) where
  Rep _ x := ∃ state args allocation,
    InitialLayout input.program forest.trees state args ∧
    ClosureRootsReached input.program (fun _ => .undefined) true allocation state x.memory args ∧
    ParametersTyped input.declaration.params.toList (inject slots args) ∧
    allocation.ArgumentsRelation (nonvoidEntries input.declaration.params.toList (inject slots args))
      x.arguments ∧
    ArgumentsCasted input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
      x.memory (input.function.parameters.map Prod.snd) x.arguments
  covers _ := by
    obtain ⟨initial, init, address, start, objects, world⟩ := input.emptyInitialWorld
    let source := GroundStatics.initialSourceOf start.sourceNext objects
    let placed := CertiLean.Runtime.ArgumentTree.layoutAll source forest.trees
    have roots : RootsRelated input.program (fun _ => .undefined) true placed.1 placed.2 := by
      have r := CertiLean.Runtime.ArgumentTree.layoutAll_reached forest.trees
        (fun tree member => CertiLean.Runtime.ArgumentTree.layout_reached
          (forest.builds (fun _ => .undefined) true tree member))
        source [] ⟨start, initial, .reached (ClosureEntryReached.initial init world),
          fun _ member => nomatch member⟩
      simpa only [List.append_nil] using r
    obtain ⟨allocation, memory, reached, values⟩ := roots
    obtain ⟨typed, targets, related, casts⟩ := sig.arguments
      (program := input.program)
      (runtime := GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
      (memory := memory)
      ((CertiLean.Runtime.ArgumentTree.layoutAll_length source forest.trees).trans arity) values
    exact ⟨⟨targets, memory, .stop⟩, placed.1, placed.2, allocation,
      ⟨initial, address, start, objects, init, world, rfl⟩, reached, typed, related, casts⟩

/-- The small-literal header mentions a big-number fallback. No generated
layer over the empty base can execute such a call, for any projection IDs.
This says nothing about a runtime with a supplied big-number layer. -/
private theorem noBig {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value}
    (big : BignumExternal external)
    (h : (GeneratedRuntime Concrete.Runtime.Interface.empty program ids).externalCall
      external arguments memory trace result finalMemory) : False := by
  obtain ⟨name, signature, named, yes⟩ := big
  have no : bignumName name = false := by
    change (((((False ∨ _) ∨ _) ∨ _) ∨ _) ∨ _) ∨ _ at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · exact h.elim
    · exact closure_bignumName named h
    · exact constructor_bignumName named h
    · exact scalarBoxing_bignumName named h
    · exact isScalar_bignumName named h
    · exact scalarSet_bignumName named h
    · exact refCount_bignumName named h
  exact Bool.noConfusion (yes.symm.trans no)

/-- Big-number calls can occur syntactically. Accept only the exact
external signatures found in the current program and checked by name. -/
noncomputable def fallbacks (input : Input) : List Clight.ExternalFunction :=
  (calleesOfKey input.program (input.identifier :: input.treeHelpers)).filterMap fun id =>
    match lookupKey id.toNat input.program.input.definitions with
    | some (.function (.external ef _ _ _)) => if bignumExternal ef then some ef else none
    | _ => none

private theorem fallback_big {input : Input} {external : Clight.ExternalFunction}
    (mem : external ∈ fallbacks input) : BignumExternal external := by
  obtain ⟨id, _, got⟩ := List.mem_filterMap.mp mem
  split at got <;> try contradiction
  split at got <;> try contradiction
  cases got
  exact bignumExternal_of_eq_true (by assumption)

/-- A closed generated graph with the runtime support of the ordinary
tree rule. Its signature is checked separately against scalar slots. -/
structure Closed (input : Input) : Prop where
  entry : lookupKey input.identifier.toNat input.program.input.definitions =
    some (.function (.internal input.function))
  closed : callsClosedCheckKey input.program (input.identifier :: input.treeHelpers) = true
  checked : calledExternalsCheckKey input.program (input.identifier :: input.treeHelpers)
    (dispatcherExternals ++ fallbacks input) = true

variable (graph : Closed input)
    (runs : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code)
    (sig : Matches input.declaration.params.toList (input.function.parameters.map Prod.snd) slots)
    (forest : Forest) (arity : forest.trees.length = input.declaration.params.toList.length)
    {B : Type} (encoding : Encoding B) (b : B)

/-- The generated runtime with the projection identifiers of this entry. -/
noncomputable abbrev runtimeAt (input : Input) (ids : ProjectionHeaderClight.Identifiers) :=
  GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids


/-- Every external call in the checked graph has at most one result. -/
theorem Closed.functional (graph : Closed input) (ids : ProjectionHeaderClight.Identifiers) :
    ClightSemantics.ExternalsFunctional
      (clightModel input.program (runtimeAt input ids))
      (CalledExternals input.program (input.identifier :: input.treeHelpers)) := by
  intro external _ _ _ _ _ _ _ _ h left right
  have func : ClightSemantics.ExternalsFunctional (clightModel input.program (runtimeAt input ids))
      (fun e => GeneratedRuntime.Payload e ∨ ReleaseExternal e) :=
    externalsFunctional_generated_payloadRelease _ _ _
  rcases List.mem_append.mp (mem_of_calledExternalsCheck
    (calledExternalsCheck_of_key graph.checked) h) with allowed | fallback
  · exact func (payloadRelease_of_mem_dispatcherExternals _ allowed) left right
  · exact (noBig (ids := ids) (program := input.program) (fallback_big fallback) left).elim

include graph in
/-- A refinement with a precondition is enough when the checked argument
layout establishes it for every initial memory. -/
theorem totalWith {pre : List SourceValue → CertiLean.Runtime.State → Prop}
    (checked : CountedReachedRuns input.program
      (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) ids p
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code pre)
    (initial : ∀ state args,
      InitialLayout input.program forest.trees state args → pre (inject slots args) state)
    (source : ∀ state args entry,
      InitialLayout input.program forest.trees state args →
      bindParams (CertiLean.Runtime.model p) input.declaration.params.toList (inject slots args)
        (Source.Model.enter state) = some entry →
      ∃ result bodyState, Exec (CertiLean.Runtime.model p) .empty entry input.code
        (.returned result bodyState) ∧
        (Represent.image encoding).holds (Source.Model.leave state bodyState) b result) :
    TotalCorrect (clightMemorySystem input.program (runtimeAt input ids) input.function)
      ((inputs input ids sig forest arity).atCalls fun _ _ h => h)
      ((MemRep.image ids encoding).outputs input.program (runtimeAt input ids)) (fun _ => b) := by
  have closed := externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
    (runtime := runtimeAt input ids) (callsClosedCheck_of_key graph.closed)
  have member : DefinedFunctions input.program (input.identifier :: input.treeHelpers) input.function :=
    ⟨_, List.mem_cons_self, lookup_of_lookupKey graph.entry⟩
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed (graph.functional ids)
      member hx.2) ?_
  rintro _ x ⟨⟨state, args, allocation, layout, reached, typed, related, casts⟩, hk⟩
  obtain ⟨entry, bound⟩ := typed.bindParams_exists (primitives := p) (Source.Model.enter state)
  obtain ⟨result, bodyState, execution, holds⟩ := source state args entry layout bound
  obtain ⟨target, final, extended, traces, steps, _, relation, value, _⟩ :=
    checked _ state entry result bodyState typed (initial state args layout) bound execution _ allocation
      x.memory x.arguments reached.entry related casts input.function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  exact ⟨(target, final),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    image_transports ids encoding _ _ _ _ _ _ _ holds relation value⟩

include graph runs in
/-- Source execution on each layout yields total correctness of the C call.
The scalar slots must be present in the checked entry signature. -/
theorem total
    (source : ∀ state args entry,
      InitialLayout input.program forest.trees state args →
      bindParams (CertiLean.Runtime.model p) input.declaration.params.toList (inject slots args)
        (Source.Model.enter state) = some entry →
      ∃ result bodyState, Exec (CertiLean.Runtime.model p) .empty entry input.code
        (.returned result bodyState) ∧
        (Represent.image encoding).holds (Source.Model.leave state bodyState) b result) :
    TotalCorrect (clightMemorySystem input.program (runtimeAt input ids) input.function)
      ((inputs input ids sig forest arity).atCalls fun _ _ h => h)
      ((MemRep.image ids encoding).outputs input.program (runtimeAt input ids)) (fun _ => b) := by
  exact totalWith graph sig forest arity encoding b runs (fun _ _ _ => trivial) source

/-- Overwriting scalar placeholders does not affect a selected object. -/
theorem inject_get {xs : Slots} {vs : List SourceValue} {n : Nat}
    (keep : xs[n]? = some none) : (inject xs vs)[n]? = vs[n]? := by
  induction n generalizing xs vs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases a <;> cases vs <;> first | rfl | simp at keep
  | succ n ih =>
    cases xs with
    | nil => simp at keep
    | cons a xs =>
      cases vs with
      | nil => cases a <;> rfl
      | cons v vs => cases a <;> exact ih keep

universe u

include graph runs sig in
/-- A field of an object argument can be returned in a function with
scalar parameters. The full source equation and the location in the
actual body are checked, independently of the values of other arguments. -/
theorem project {A : Type u} {a : A} (field : ObjectArgument a)
    (x : Focus field.image) (pre post : List RootImage)
    (arity : (x.group pre post).length = input.declaration.params.toList.length)
    (keep : slots[pre.length]? = some none)
    (result : A) (agree : a = result)
    (computed : Focus.walk field.image
      (fun y => parameterSlot y input.declaration.params.toList == some pre.length)
      x.path input.code = some field.image) :
    let machine := clightMemorySystem input.program (runtimeAt input ids) input.function
    let calls := (inputs input ids sig (x.forest pre post) arity).atCalls fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds ids n y.2 i y.1 ∧ field.rep b i) ↔ b = result := by
  have correct := total graph runs sig (x.forest pre post) arity
    (TreeCheck.fixedImage field.image) () (by
      intro state args entry layout bound
      obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
      have reads := x.group_read pre post (GroundStatics.initialSourceOf alloc.sourceNext objects)
      change CertiLean.Runtime.ArgumentTree.layoutAll _ (x.group pre post) = _ at laid
      rw [laid] at reads
      obtain ⟨_, v, found, see⟩ := reads
      refine Focus.walk_exec ?_ computed
      intro y hit
      obtain ⟨heap, localRead⟩ := binding bound y
      rw [eq_of_beq hit] at localRead
      rw [← inject_get keep] at found
      exact ⟨v, localRead.trans found,
        (see _ ⟨Nat.le_refl _, fun _ _ => rfl⟩).transport heap⟩)
  refine ⟨correct.2, ?_⟩
  intro x hx y hy b
  obtain ⟨d, held⟩ := correct.1 () x hx y hy
  constructor
  · rintro ⟨_, _, seen, represented⟩
    exact (field.unique held seen represented).trans agree
  · rintro rfl
    exact ⟨_, _, held, agree ▸ field.given⟩
end CertiLean.EndToEnd.Mixed
