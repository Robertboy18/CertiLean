/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Action
public import CertiLean.Tactic.Certify.CheckedTable.Linked
public import CertiLean.Tactic.Certify.Directory.Linked

/-!
# Checking process calls at emitted external definitions
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)

variable {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {snapshot : Memory.State} {need : RouteConfig}
  {code : Name → Value} {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers}
  {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Lean.Compiler.LCNF.Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- The C declarations are constant across answers and schedules. -/
def declarations : List (Clight.Ident × Clight.GlobDef) :=
  Action.all.map fun a => (LP64ClightContext.sourceIdentifier a.symbol, .function (callee a))

/-- The program must define these externals at the actual erased signatures. -/
def Matches (program : CheckedProgram) : Prop :=
  Action.all.map (CheckedTable.definition program Action.symbol) = Action.all.map bindings.fundef

/-- The exact profile information used at these C declarations. -/
structure Linked (program : CheckedProgram) (need : RouteConfig) (strings : Prop := RouteStrings program) : Prop where
  member : ∀ a, (LP64ClightContext.sourceIdentifier (Action.symbol a),
    Clight.GlobDef.function (callee a)) ∈ program.input.definitions
  reads : Enabled need strings
  scheduled : need.survives = true

/-- The process table reads the path and environment of spawn even when
no ordinary call in this translation unit takes a string. -/
theorem linkedWith {strings : Prop} (read : strings) (matched : Matches program) (arrays : need.arrays = true)
    (scalars : need.scalars = true) (tags : need.tags = true) (handles : need.handles = true)
    (survives : need.survives = true) :
    Linked program need strings where
  member a := mem_of_functionAt (List.map_inj_left.mp matched a a.mem_all)
  reads := ⟨(RouteNeeds.survives_iff.mp survives).1, arrays, scalars, tags, handles, read⟩
  scheduled := survives

/-- Omit a prototype exactly when the corresponding operation is
disabled. The body checker requires a prototype at every call site. -/
def bindingsFor (used : Action → Bool) : CheckedTable.Bindings Action where
  fundef a := if used a then some (callee a) else none
  resultScalar _ := none

/-- The enabled operations are read from the recorded C file. -/
def present (program : CheckedProgram) : Action → Bool :=
  CheckedTable.enabled program Action.symbol

/-- Every prototype present in the file has the required signature.
An absent declaration has no binding available to a body witness. -/
def MatchesPresent (program : CheckedProgram) : Prop :=
  Action.all.map (CheckedTable.definition program Action.symbol) =
    Action.all.map (bindingsFor (present program)).fundef

/-- Every enabled operation has a real declaration, at the same file
and runtime profile as the body that uses it. -/
structure LinkedAt (program : CheckedProgram) (need : RouteConfig) (strings : Prop)
    (used : Action → Bool) : Prop where
  member : ∀ a, used a = true → (LP64ClightContext.sourceIdentifier a.symbol,
    Clight.GlobDef.function (callee a)) ∈ program.input.definitions
  reads : Enabled need strings
  scheduled : need.survives = true

/-- Complete collectors supply all four declarations. -/
theorem Linked.all {strings : Prop} (h : Linked program need strings) :
    LinkedAt program need strings (fun _ => true) :=
  ⟨fun a _ => h.member a, h.reads, h.scheduled⟩

/-- A check over all symbols discharges the declaration condition for
every binding, including a file using only a subset of the operations. -/
theorem linkedPresent {strings : Prop} (read : strings) (matched : MatchesPresent program)
    (arrays : need.arrays = true) (scalars : need.scalars = true) (tags : need.tags = true)
    (handles : need.handles = true) (survives : need.survives = true) :
    LinkedAt program need strings (present program) where
  member a on := by
    have found := List.map_inj_left.mp matched a a.mem_all
    exact mem_of_functionAt (by simpa only [CheckedTable.definition, bindingsFor, on, ↓reduceIte] using found)
  reads := ⟨(RouteNeeds.survives_iff.mp survives).1, arrays, scalars, tags, handles, read⟩
  scheduled := survives

/-- A successful body lookup fixes both presence and the complete C type. -/
theorem binding_eq {used : Action → Bool} {a : Action} {fn : Clight.Fundef}
    (found : (bindingsFor used).fundef a = some fn) :
    used a = true ∧ fn = callee a := by
  by_cases h : used a = true
  · exact ⟨h, (Option.some.inj (by simpa only [bindingsFor, h, ↓reduceIte] using found)).symm⟩
  · simp [bindingsFor, h] at found

/-- An ordinary string reader supplies the evidence used at publication. -/
theorem linked (matched : Matches program) (arrays : need.arrays = true)
    (scalars : need.scalars = true) (tags : need.tags = true) (handles : need.handles = true)
    (survives : need.survives = true) (strings : DirectoryRead.readsStrings program = true) :
    Linked program need :=
  linkedWith (DirectoryRead.strings_of_check strings) matched arrays scalars tags handles survives

variable {strings : Prop}

/-- A declaration lookup identifies the operation, even under erasure. -/
theorem defines (a : Action) (id : Clight.Ident) (fn : Clight.Fundef)
    (resolution : LP64ClightContext.context.identifier a.symbol = some id)
    (member : (id, .function fn) ∈ declarations) : fn = callee a := by
  obtain ⟨other, _, eq⟩ := List.mem_map.mp member
  have resolved : LP64ClightContext.sourceIdentifier a.symbol = id := Option.some.inj resolution
  obtain ⟨same, defn⟩ := Prod.mk.inj eq
  cases Action.symbol_inj (LP64ClightContext.sourceIdentifier_injective (same.trans resolved.symm))
  exact (Clight.GlobDef.function.inj defn).symm

/-- The parameters are taken from this invocation, with the embedding
and selected tasks of the actual entry. -/
def entries (cls : Classes) (slots : Slots) (gives : ForeignAnswers) : List Contract.Entry :=
  Action.all.map (runtimeEntry cls slots gives)

/-- Each of the four source operations is justified by the rule attached
to the real C symbol. The scheduler is attached only to get. -/
theorem action_refines {used : Action → Bool} (framed : ghost.Framed) [ghost.headed.Route initial]
    (registered : FixedTask.Registered slots initial) (link : LinkedAt program need strings used)
    {a vs s t r} (step : (actions cls slots gives).Step a vs s t r) :
    EntryRefines (WithCounts 0 (FixedTask.Tie (FixedTask.selected slots initial) need code strings ghost.headed initial)) ids
      (runtimeEntry cls slots gives a) ghost.headed (presentBy a.dropped vs) s t r := by
  cases a with
  | child op => exact refines (op := op) framed link.reads step
  | get => exact FixedTask.refines framed link.scheduled registered step

/-- Every typed call at a checked declaration runs under the caller's
invariant, for any recursive relation within the covered calls. -/
theorem callsAt {used : Action → Bool} (framed : ghost.Framed) [ghost.headed.Route initial]
    (registered : FixedTask.Registered slots initial) (link : LinkedAt program need strings used)
    (contracts : ContractLayer.IncludesOf (entries cls slots gives) runtime ghost.headed)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable (actions cls slots gives)).call Source.Model.enter Source.Model.leave
        f args s t v) :
    TableCallsRefineAt (actions cls slots gives)
      (WithCounts 0 (FixedTask.Tie (FixedTask.selected slots initial) need code strings ghost.headed initial))
      program runtime ids P primitives context caller R (definitions := declarations) := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee
    (fun a => (runtimeEntry cls slots gives a).spec.arguments) ?_
    (fun _ _ _ _ _ step => (actionFrame step).2.1) (fun _ _ _ _ _ => id) defines closed ?_
  · intro a
    rw [← runtimeEntry_fundef cls slots gives a]
    exact ⟨_, _, rfl⟩
  · intro a _ _ _ _ _ _ _ _ _ step typed
    rw [← runtimeEntry_fundef cls slots gives a]
    exact ((action_refines framed registered link step).externalCallRunAt contracts
      (List.mem_map_of_mem a.mem_all) typed).fundefCallRunAt _ _

/-- Recover the complete collector rule for the original table. -/
theorem calls (framed : ghost.Framed) [ghost.headed.Route initial]
    (registered : FixedTask.Registered slots initial) (link : Linked program need strings)
    (contracts : ContractLayer.IncludesOf (entries cls slots gives) runtime ghost.headed)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable (actions cls slots gives)).call Source.Model.enter Source.Model.leave
        f args s t v) :
    TableCallsRefineAt (actions cls slots gives)
      (WithCounts 0 (FixedTask.Tie (FixedTask.selected slots initial) need code strings ghost.headed initial))
      program runtime ids P primitives context caller R (definitions := declarations) :=
  callsAt framed registered link.all contracts closed

/-- The operation returns an object in either the normal or error arm. -/
theorem typed {a type} (ty : ExternResultType (bindings.resultScalar a) type)
    {args s t v} (step : (actions cls slots gives).Step a args s t v) : GeneratedValueType v type := by
  have object := (actionFrame step).1
  cases v with
  | heap => exact .heap _ _ ty
  | tagged => exact .tagged _ _ ty
  | scalar => exact object.elim

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
