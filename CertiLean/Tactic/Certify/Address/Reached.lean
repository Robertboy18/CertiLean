/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Run

/-!
# Counted address readers on reached memories
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {p : Placement} {base : BlockAllocation} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry} {gives : Source.Model.ForeignAnswers}
  {rt : MpzGhost → Runtime.Interface}
  {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}

/-- The unmodified source application relation, for files with no closures. -/
noncomputable def source (file : CheckedTable.File input) (p : Placement)
    (base : BlockAllocation) (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) :=
  file.source (table p base) value (Source.Model.primsAt file.smallTags).applyClosure gives

/-- An address reader with no closure operations has no application premise. -/
theorem Verified.reached {stores : Bool} (v : Verified file member ordinary stores)
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p))
    (typed : file.TypedCells value)
    (premise : ReachedPremise file.need (file.warm value) held)
    (closed : file.need.closures = false) :
    CountedStaticReachedRunsAt codes input.program
      (fun a heap => rt (MpzGhost.withMalloc a heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((source file p base value gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved a m => held s reserved a m ∧ base.Extends a)
      member.function member.declaration member.code := by
  apply CheckedTable.File.reached (T := table p base) (gives := gives)
    (apply := (Source.Model.primsAt file.smallTags).applyClosure) premise base.Extends
  refine v.warm runtime typed ?_ ?_
  · exact (Source.Model.routePrims_keepsInPlace _ _).withWarmCells _
  · intro _ _ on
    cases Bool.false_ne_true (closed.symm.trans on)

/-- Every supplied callback has to run its actual code in the same
program and runtime, including at the given nesting depth. -/
theorem Verified.reachedWithCallbacks {stores : Bool} (v : Verified file member ordinary stores)
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p))
    (typed : file.TypedCells value)
    (premise : ReachedPremise file.need (file.warm value) held)
    (calls : SourceCalls) (depth : Nat)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : file.Callbacks value rt codes calls depth) :
    CountedStaticReachedRunsAt codes input.program
      (fun a heap => nestedRouteBase input.program rt (depth + 1) (MpzGhost.withMalloc a heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((file.source (table p base) value (MatchedApplyClosure calls) gives).closeCallsAt
        file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved a m => held s reserved a m ∧ base.Extends a)
      member.function member.declaration member.code :=
  CheckedTable.File.reached premise base.Extends <|
    v.warm (CheckedTable.nested runtime _) typed (CheckedTable.File.inPlace callbacks)
      (CheckedTable.File.Applications.ofCallbacks callbacks pointers)

end CertiLean.CompCert.V318.Concrete.Runtime.Address
