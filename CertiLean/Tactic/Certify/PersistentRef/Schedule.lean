/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ReferenceSchedule
public import CertiLean.Tactic.Certify.PersistentRef.Header
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Tables

/-!
# Persistent references under the standard scheduler

Keep the complete counted-ref operation at the same C symbol. The
persistent case uses that operation's ABI and original rule, with the
checked slot fact at the instant of access. The scheduling predicate
and the target rules for changes by other threads are unchanged.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef
open CertiLean.Source.Model (ForeignAnswers RuntimeTable RefOp CallFamily)

namespace CertiLean.Tactic.Certify.PersistentRef

open Contract.RefCell

/-- The extra slot fact applies only to uncounted references. It is
therefore preserved by every ordinary matched scheduling change. -/
theorem persistent : AtBlocks.OnPersistent Represented :=
  ⟨represented, fun _ _ _ _ counted fixed => absurd fixed counted⟩

/-- The additional obligations of the ordinary table dispatcher hold:
byte arrays cannot alias this payload, and every reference write gives
the representation and the right to write the same word again. -/
theorem preserved : AtBlocks.Preserved Represented where
  toOnPersistent := persistent
  keeps := Slots.keeps
  byteArray := fun _ _ _ _ _ _ _ payload _ _ ref => nomatch payload.symm.trans ref
  reference := fun _ _ _ _ _ _ block write _ _ found => ⟨found ▸ block, write _ found⟩

/-- Use the original external's rule and the caller's scheduling policy. -/
def scheduledEntry (gives : ForeignAnswers) (op : Op) : Contract.Entry :=
  (entry op.base).beside op.base.dropped op.own (gives.others op.base.symbol)

variable {gives : ForeignAnswers} {op : Op} {args : List SourceValue}
  {s t : CertiLean.Runtime.State} {old : SourceValue} {ghost : MpzGhost}
  {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}
  {ids : ProjectionHeaderClight.Identifiers}

/-- The existing counted-reference rule remains valid when the
surrounding world also tracks each uncounted receiver. -/
theorem countedRef {r : RefOp} (framed : ghost.Framed) (on : need.survives = true)
    (step : r.Step args s t old) :
    RuleRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      ((entry r).rule ghost.headed) (presentBy r.dropped args) s t old := by
  refine RefCall.refines (op := r)
    (AtBlocks.alongAllocate represented (RouteTie.keepsAllocationWith framed.headed true))
    (Along.increment (RouteTie.tableKeeps framed).increment)
    (Along.replace (RouteTie.keepsReplacement framed.headed true)) (preserved.supports framed ?_) step
  change (!r.accesses || need.survives) = true
  rw [on, Bool.or_true]

/-- Specialize to the two operations with an alternative persistent rule. -/
theorem counted (framed : ghost.Framed) (on : need.survives = true)
    (step : op.base.Step args s t old) :
    RuleRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      ((entry op.base).rule ghost.headed) (presentBy op.base.dropped args) s t old := by
  exact countedRef framed on step

/-- At an ordinary call use the entry and schedule of the original
table, including the absence of scheduling at allocation. -/
theorem ordinaryRefines {r : RefOp} (framed : ghost.Framed) [ghost.headed.Route base]
    (on : need.survives = true) (step : CallFamily.Step gives (.fixed .refs) r args s t old) :
    EntryRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      ((CallFamily.fixed .refs).besideEntry gives entry r) ghost.headed
      (presentBy r.dropped args) s t old := by
  have := Contract.RefCell.entry_exact (op := r)
  cases h : (CallFamily.fixed .refs).concurrent r with
  | false =>
    rw [CallFamily.besideEntry_of_own (kind := .fixed .refs) (entry := entry) (gives := gives) h]
    exact .of_part (part := .all) rfl
      (countedRef (r := r) framed on (CallFamily.Step.own h step)).each
  | true =>
    rw [CallFamily.besideEntry_of_concurrent (kind := .fixed .refs) (entry := entry) (gives := gives) h]
    exact EntryRefines.beside (persistent.survives framed on).1 (persistent.survives framed on).2
      (fun step => ⟨.all, rfl, (countedRef (r := r) framed on step).each⟩)
      (CallFamily.Step.of_concurrent h step)

/-- Every ordinary operation already appears in the runtime table
contracts at the caller's answers. -/
theorem ordinary_mem (r : RefOp) :
    (CallFamily.fixed .refs).besideEntry gives entry r ∈ routeTableEntries gives :=
  mem_routeTableEntries (kind := .fixed .refs) (List.mem_map_of_mem
    (f := (CallFamily.fixed .refs).besideEntry gives entry) r.mem_all)

/-- At the actual time of access either rule refines every possible
outcome of the same external, keeping all persistent slot facts. -/
theorem own (framed : ghost.Framed) (on : need.survives = true)
    (step : op.own args s t old) :
    EachRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      ((entry op.base).within Contract.Outcomes.all ghost.headed)
      (presentBy op.base.dropped args) s t old := by
  rcases step with ordinary | ⟨a, act, σ, α, world, eq, rfl, run⟩
  · have := Contract.RefCell.entry_exact (op := op.base)
    exact (counted (op := op) framed on ordinary).each
  · rw [eq, visible]
    exact route framed on run

/-- Every permitted interleaving refines the corresponding target call.
The arguments, scheduling predicate and returned word stay unchanged. -/
theorem scheduledRefines (framed : ghost.Framed) [ghost.headed.Route base]
    (on : need.survives = true) (step : (scheduled gives).Step op args s t old) :
    EntryRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      (scheduledEntry gives op) ghost.headed (presentBy op.base.dropped args) s t old :=
  EntryRefines.beside (persistent.survives framed on).1 (persistent.survives framed on).2
    (fun step => ⟨.all, rfl, own (op := op) framed on step⟩) step

end CertiLean.Tactic.Certify.PersistentRef
