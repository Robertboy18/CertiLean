/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Read
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Simulation.Concrete.Call.TableCalls

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Directory reads as additional counted calls

The ordinary runtime table has no directory read. A program that links
`lean_io_read_dir` may use the additional contract below. The simulation
works for every memory the runtime chooses for the answer, and preserves the
route tie for the rest of the program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead (row answers table)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The extra row cannot shadow a primitive or a registered operation. -/
theorem outside : row.name ∉ Source.primNames ∧ row.name ∉ CertiLean.Runtime.Primitives.tableNames := by
  change ``System.FilePath.readDir ∉ Source.primNames ∧
    ``System.FilePath.readDir ∉ CertiLean.Runtime.Primitives.tableNames
  decide +kernel

/-- No choice of answers or schedules allows the old tables to read a directory. -/
theorem stuck (externs : Source.Model.Externs) (smallTags : Bool)
    (args : List SourceValue) (state later : CertiLean.Runtime.State) (result : SourceValue) :
    ¬ (Source.Model.routePrims externs smallTags).call row.name args state later result := by
  intro call
  apply Source.Model.Prim.not_of_not_mem outside.1 (vs := args)
    (s := state) (s' := later) (r := result)
  cases externs with
  | none => exact call
  | tables => exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames outside.2 call

variable {gives : Source.Model.ForeignAnswers}

/-- The additional call retains exactly the restrictions of the fresh directory row. -/
theorem call_iff {externs : Source.Model.Externs} {smallTags : Bool}
    {args : List SourceValue} {state later : CertiLean.Runtime.State} {result : SourceValue} :
    ((Source.Model.routePrims externs smallTags).withTable (table gives)).call
      row.name args state later result ↔ row.Step (answers gives) args state later result :=
  Source.Model.CallTable.call_withTable_of_stuck (table gives) () (stuck externs smallTags)

/-- A single C contract with one part per permitted path and answer. -/
def entry (gives : Source.Model.ForeignAnswers) := Contract.foreignEntry (answers gives) row

/-- The exact prototype inferred from the one borrowed argument and erased world. -/
def declaration : Clight.Ident × Clight.GlobDef :=
  (LP64ClightContext.sourceIdentifier row.symbol, .function (ForeignCalls.callee row))

variable {initial : BlockAllocation} {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
  {context : Direct.Context} {caller : Clight.Function}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- Every call satisfying the selected answer part simulates its source step. -/
theorem refines (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : ForeignCalls.supports need row = true) (used : strings)
    {args : List SourceValue} {s t : CertiLean.Runtime.State} {v : SourceValue}
    (step : row.Step (answers gives) args s t v) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed initial)) ids
      (entry gives) ghost.headed (presentBy row.dropped args) s t v := by
  have law := ForeignCalls.laws (need := need) (code := code) (strings := strings)
    (base := initial) framed
  obtain ⟨part, member, runs⟩ :=
    ForeignCalls.call (ids := ids) law (ForeignCalls.access framed on (fun _ => used)) step
  exact EntryRefines.of_part member runs

/-- A well-typed closed call with this row runs in any program containing the declaration. -/
theorem calls (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : ForeignCalls.supports need row = true) (used : strings)
    (contracts : ContractLayer.IncludesOf [entry gives] runtime ghost.headed)
    (closed : ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (table gives)).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt (table gives)
      (WithCounts 0 (RouteTie need code strings ghost.headed initial)) program runtime ids P primitives
      context caller R (definitions := [declaration]) := by
  refine TableCallsRefineAt.of_runs (q := primitives) (fun _ => ForeignCalls.callee row)
    (fun _ => (entry gives).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => (Source.Model.ForeignCall.StepWith.frame step).1)
    (fun _ _ _ _ _ => id) ?_ closed ?_
  · intro _ _ _ _ member
    exact Clight.GlobDef.function.inj (Prod.mk.inj (List.mem_singleton.mp member)).2
  · intro _ _ _ _ _ _ _ _ _ _ step typed
    exact ((refines framed on used step).externalCallRunAt contracts (.head _) typed).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
