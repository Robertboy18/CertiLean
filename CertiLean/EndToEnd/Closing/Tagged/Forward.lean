/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Tagged.Publication

/-! # Initializing a reader through a helper that reads a tagged once cell -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace TaggedPublication

/-- The actual call and the stores of publication lead to a memory satisfying the postcondition. -/
def Run (program : CheckedProgram) (fn : Clight.Function) (slot cell : Clight.Ident)
    (n : Nat) (memory : Memory.State) (post : Memory.State → Prop) : Prop :=
  let model := clightModel program (dispatcher program)
  ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
    ∃ later traces released,
      ClightSemantics.Steps model (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal fn) [] (.call (some dst) caller locals temps k) memory)
        traces (.executing caller .skip k locals (temps.set dst (.long (taggedWord n))) later) ∧
      Stores program slot cell n later released ∧ post released

/-- Two initializer calls from program entry with explicit publication between calls.
No preexisting warm cells are assumed. -/
def Runs (input : Input) (read : input.ObjectColdRead)
    (helper : Input) (inner : helper.ObjectColdRead) (n : Nat) : Prop :=
  (∃ rest, input.code = .let read.declaration rest) ∧
  (∃ rest, helper.code = .let inner.declaration rest) ∧
  helper.program = input.program ∧
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    Run input.program inner.initFunction inner.slot inner.cell n initial fun prepared =>
    Run input.program read.initFunction read.slot read.cell n prepared fun released =>
    ∃ next, OnceRunsAt input.program
      ⟨[(read.name, read.slot, read.cell)], fun _ => .tagged n⟩
      input.function input.declaration input.code (globals input.program) next source released

/-- Invoke the checked forwarding module with the inner cell warm. -/
theorem forward (input : Input) (read : input.ObjectColdRead) (n : Nat)
    (init helper : Input) (inner : helper.ObjectColdRead)
    (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (forwarder : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (arity : helper.declaration.params.toList.length = 1)
    (load : readReturn? helper.code = some inner.name)
    (typed : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (typeInner : Direct.ofImpureType inner.declaration.type = .ok .leanObjectPointer)
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ [inner.entry], GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt
        (TablesWarm [init, helper] input.program.input [] [inner.entry] value)
        input.program (dispatcher input.program) dispatcherIds
        (GlobalInfo.ofDecls [init.declaration, helper.declaration])
        (tablesStored [] [inner.entry] value)
        [init.declaration, helper.declaration] init.function init.declaration init.code)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ [read.entry], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
        input.function input.declaration input.code)
    {initial prepared : Memory.State} {allocation : BlockAllocation}
    (permissions : Writable input.program read.slot read.cell initial)
    (kept : Keeps input.program initial prepared)
    (relation : AllocationStateRelation dispatcherIds (globals input.program) allocation source prepared)
    (warm : (OnceStatics.mk [(inner.name, inner.slot, inner.cell)] (fun _ => .tagged n)).Warm
      input.program.input (globals input.program) allocation prepared) :
    Run input.program read.initFunction read.slot read.cell n prepared fun released =>
    ∃ next, OnceRunsAt input.program
      ⟨[(read.name, read.slot, read.cell)], fun _ => .tagged n⟩
      input.function input.declaration input.code (globals input.program) next source released := by
  let value : Name → SourceValue := fun _ => .tagged n
  let P := [init.declaration, helper.declaration]
  obtain ⟨parameter, params⟩ := List.length_eq_one_iff.mp arity
  obtain ⟨final, exec, restored⟩ := forwardErased?_run
    (globals := GlobalInfo.ofDecls P) (P := P) (stored := tablesStored [] [inner.entry] value)
    (state := source) (value := .tagged n) forwarder (by simp [P]) body params load
    (tablesStored_of_cell (entry := inner.entry) (List.mem_singleton_self _))
    (by intro a eq; cases eq)
  have counts : CountsReady 0 allocation source prepared := by
    intro a o lookup
    simp [source, GroundStatics.initialSource, GroundStatics.initialSourceOf] at lookup
  have reader := claim value (by
    intro e h; obtain rfl := List.mem_singleton.mp h; exact .tagged n _ typed)
  intro caller locals temps k dst
  obtain ⟨target, later, next, traces, steps, _, frame, relatedState, _, _, related, _⟩ :=
    refines value (by
      intro e h; obtain rfl := List.mem_singleton.mp h; exact .tagged n _ typeInner)
      [] source (Source.Model.enter source) (.tagged n) final (by rw [empty]; exact .nil)
      (by rw [empty]; rfl) exec (globals input.program) allocation prepared [] caller locals
      temps k dst ⟨fun _ _ _ h => False.elim (List.not_mem_nil h), warm⟩ relation counts trivial
      (fun b h => (kept b h).1) .nil (by rw [noArgs]; exact .nil)
  rw [restored] at relatedState
  have result : target = .long (taggedWord n) := by cases related.representation; rfl
  subst target
  obtain ⟨released, stores, keeps, after, ready⟩ :=
    publish read.name permissions (kept.call frame) relatedState related
  rw [function] at steps
  exact ⟨later, traces, released, steps, stores, next,
    reader.atWarm after (fun b h => (keeps b h).1) ready⟩

/-- Start with the checked literal computation, publish its word and use the forwarding
module to supply the caller of the original reader. -/
theorem of_checked (input : Input) (read : input.ObjectColdRead)
    (rest : Code .impure) (shape : input.code = .let read.declaration rest)
    (n : Nat) (init helper : Input) (inner : helper.ObjectColdRead) (tail : Code .impure)
    (head : helper.code = .let inner.declaration tail)
    (same : helper.program = input.program)
    (outerCells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (innerCells : OnceStatics.cellsDefinedCheck helper.evaluation.lowered.definitions
      [(inner.name, inner.slot, inner.cell)] (fun _ => .int64) = true)
    (parameters : inner.initFunction.parameters = [])
    (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (forwarder : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (arity : helper.declaration.params.toList.length = 1)
    (load : readReturn? helper.code = some inner.name)
    (typed : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (typeInner : Direct.ofImpureType inner.declaration.type = .ok .leanObjectPointer)
    (refines : ∀ value : Name → SourceValue,
      (∀ entry ∈ [inner.entry], GeneratedValueType (value entry.1) entry.2.1) →
      WarmModuleCountedRefinesAt
        (TablesWarm [init, helper] input.program.input [] [inner.entry] value)
        input.program (dispatcher input.program) dispatcherIds
        (GlobalInfo.ofDecls [init.declaration, helper.declaration])
        (tablesStored [] [inner.entry] value)
        [init.declaration, helper.declaration] init.function init.declaration init.code)
    (claim : ∀ value : Name → SourceValue,
      (∀ entry ∈ [read.entry], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
        input.function input.declaration input.code)
    (small : n < 2 ^ 31)
    (computes : CertiLean.Runtime.Header.Inline.Computes input.program
      (dispatcher input.program) inner.initFunction [] (.long (taggedWord n))) :
    Runs input read helper inner n := by
  have fits : n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [CertiLean.Runtime.smallNatBound_lean64]
    omega
  have literal : OnceInitRefines input.program inner.initFunction (.tagged n) :=
    OnceInitRefines.of_computes parameters computes (fun _ => ⟨.tagged n fits, trivial⟩)
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  have writableInner := writable inner (initial := initial) (by rw [same]; exact initialized)
    innerCells
  rw [same] at writableInner
  have kept : Keeps input.program initial initial := by
    intro b h
    obtain ⟨_, symbol⟩ := h
    exact ⟨Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup initialized symbol, fun _ _ => rfl⟩
  refine ⟨⟨rest, shape⟩, ⟨tail, head⟩, same, initial, initialized, ?_⟩
  intro caller locals temps k dst
  obtain ⟨target, later, next, traces, steps, _, frame, relation, related, _⟩ :=
    literal.2 source (globals input.program) (BlockAllocation.entry initial.nextBlock) initial
      [] caller locals temps k dst ((input.onceInitialWorld initialized).1 _)
      (fun b h => (kept b h).1) .nil (by rw [parameters]; exact .nil)
  have result : target = .long (taggedWord n) := by cases related.representation; rfl
  subst target
  obtain ⟨prepared, stores, keeps, after, warm⟩ :=
    publish inner.name writableInner (kept.call frame) relation related
  exact ⟨later, traces, prepared, steps, stores, forward input read n init helper inner function
    empty noArgs forwarder body arity load typed typeInner refines claim
    (writable read initialized outerCells) keeps after warm⟩

end TaggedPublication
end CertiLean.EndToEnd.Closing
