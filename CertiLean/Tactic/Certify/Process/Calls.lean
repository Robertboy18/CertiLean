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
structure Linked (program : CheckedProgram) (need : RouteConfig) : Prop where
  member : ∀ a, (LP64ClightContext.sourceIdentifier (Action.symbol a),
    Clight.GlobDef.function (callee a)) ∈ program.input.definitions
  reads : Enabled need (RouteStrings program)
  scheduled : need.survives = true

/-- Check the declaration, string reader and heap requirements against
the program and the chosen profile. -/
theorem linked (matched : Matches program) (arrays : need.arrays = true)
    (scalars : need.scalars = true) (tags : need.tags = true) (handles : need.handles = true)
    (survives : need.survives = true) (strings : DirectoryRead.readsStrings program = true) :
    Linked program need where
  member a := mem_of_functionAt (List.map_inj_left.mp matched a a.mem_all)
  reads := ⟨(RouteNeeds.survives_iff.mp survives).1, arrays, scalars, tags, handles,
    DirectoryRead.strings_of_check strings⟩
  scheduled := survives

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
theorem action_refines (framed : ghost.Framed) [ghost.headed.Route initial]
    (registered : FixedTask.Registered slots initial) (link : Linked program need)
    {a vs s t r} (step : (actions cls slots gives).Step a vs s t r) :
    EntryRefines (WithCounts 0 (FixedTask.Tie (FixedTask.selected slots initial) need code (RouteStrings program) ghost.headed initial)) ids
      (runtimeEntry cls slots gives a) ghost.headed (presentBy a.dropped vs) s t r := by
  cases a with
  | child op => exact refines (op := op) framed link.reads step
  | get => exact FixedTask.refines framed link.scheduled registered step

/-- Every typed call at a checked declaration runs under the caller's
invariant, for any recursive relation within the covered calls. -/
theorem calls (framed : ghost.Framed) [ghost.headed.Route initial]
    (registered : FixedTask.Registered slots initial) (link : Linked program need)
    (contracts : ContractLayer.IncludesOf (entries cls slots gives) runtime ghost.headed)
    (closed : ∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable (actions cls slots gives)).call Source.Model.enter Source.Model.leave
        f args s t v) :
    TableCallsRefineAt (actions cls slots gives)
      (WithCounts 0 (FixedTask.Tie (FixedTask.selected slots initial) need code (RouteStrings program) ghost.headed initial))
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

/-- The operation returns an object in either the normal or error arm. -/
theorem typed {a type} (ty : ExternResultType (bindings.resultScalar a) type)
    {args s t v} (step : (actions cls slots gives).Step a args s t v) : GeneratedValueType v type := by
  have object := (actionFrame step).1
  cases v with
  | heap => exact .heap _ _ ty
  | tagged => exact .tagged _ _ ty
  | scalar => exact object.elim

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
