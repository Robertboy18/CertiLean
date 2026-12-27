/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.OrderedRuns
public import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion
public import CertiLean.Tactic.Certify.Route.Numbers.Site
public import CertiLean.Tactic.Certify.Route.Numbers.WordReady

/-! # Numeric initialization stages

The conversions of heap-backed integers are needed only for the
initializer calls. All calls run in one runtime, which meets their
contracts (`Contract.BigWord.entries`). The common store proof gives
the postcondition at the memory reached after the whole sequence.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- An ordinary body keeps its certificate. A conversion must justify the
specific cell read and must reference only earlier cells. -/
def At (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (rt : Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (decls : List (Decl .impure)) (inits : List (Name × Clight.Ident))
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (u : CellUnit) : Prop :=
  match cast? u.code with
  | some q => u.cells ⊆ filled ∧ q.Ready program ids inits u
  | none => if Literal.accepts u.code then Literal.Ready program inits u
            else CellReady good program rt ids decls inits members pointers filled u

/-- The dependency order tracks direct slots and once cells separately. -/
def Ready (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (rt : Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (decls : List (Decl .impure)) (inits : List (Name × Clight.Ident)) (members : List Closing.Input) :
    List (Name × Clight.Ident) → List (Name × Expr × Clight.Ident × Clight.Ident) →
      InitializerOrder → Prop
  | _, _, .done => True
  | ps, cs, .assign u rest => At good program rt ids decls inits members ps cs u ∧
      Ready good program rt ids decls inits members (ps ++ [u.pointer]) cs rest
  | ps, cs, .fill u rest => At good program rt ids decls inits members ps cs u ∧
      Ready good program rt ids decls inits members ps (cs ++ [u.cell]) rest

variable {need : RouteConfig} {strings : Prop} {ghost : MpzGhost} {entry : BlockAllocation}
  {program : CheckedProgram} {rt : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
  {decls : List (Decl .impure)} {inits pointers : List (Name × Clight.Ident)}
  {members : List Closing.Input} {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {s last : CertiLean.Runtime.State} {value : Name → SourceValue}
  {u : CellUnit} {order : InitializerOrder}
  (meets : ContractLayer.IncludesOf Contract.BigWord.entries rt ghost.headed)
  (framed : ghost.Framed) (all : need.MarksAll)
  [route : ghost.headed.Route entry]
  (data : DataRuntimeIncludes rt program ids) (contracts : ContractLayer.Includes rt ghost.headed)
  (globals : ∀ id b, (Global.ofProgram program.input).findSymbol id = some b →
    b.toNat < entry.targetNext.toNat)

include meets framed all data contracts globals route

/-- Execute the selected body in a runtime that meets the contracts of the conversions. A cast has only a
scalar result, and the source and target calls preserve the objects represented by earlier cells. -/
theorem At.step {reserved : Block → Prop} {a : BlockAllocation} {m : Memory.State}
    (ready : At (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program rt ids decls inits members pointers filled u)
    (source : Exec (CertiLean.Runtime.model (machine u (Closing.tablesStored u.pointers u.cells value)))
      .empty (Source.Model.enter s) u.code (.returned (value u.cell.1) last)) :
    CellStep need noCode strings ghost entry entry program rt ids inits members pointers value
      filled u s (Source.Model.leave s last) reserved a m := by
  unfold At at ready
  cases kind : cast? u.code <;> simp only [kind] at ready <;> rw [machine, kind] at source
  case none =>
    split at ready
    · exact ready.step framed all data (meets.mono fun _ h => List.mem_append_right _ h) globals source
    intro extension old held valid tables typed
    obtain ⟨init, fn, target, middle, world, traces, named, defined, returns, grown, kept,
      initial, related, resultTyped, stays⟩ :=
      ready.run (start := entry) source old held valid tables typed
    exact ⟨init, fn, target, middle, world, traces, named, defined, returns, grown, kept, initial,
      related, resultTyped, RouteTie.markReady initial all (extension.trans grown) stays globals _,
      stays⟩
  case some q =>
    intro extension old held valid tables typed
    obtain ⟨prior, init, fn, named, defined, params, calls⟩ := ready
    have covered : ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] rt ghost.headed := by
      apply meets.mono
      intro contract h
      obtain rfl := List.mem_singleton.mp h
      apply List.mem_append_left
      apply List.mem_map_of_mem
      cases q.kind <;> simp [Contract.OfNat.kinds]
    have warm := (tables.subset (List.Subset.refl _) (List.Subset.refl _) prior).2
    obtain ⟨target, middle, world, traces, returns, grown, kept, rel, ⟨counts, tie⟩, related, ok⟩ :=
      calls rt need strings ghost entry value s last data.isScalar contracts covered framed
        (fun c h => typed c (prior h)) source reserved a m [] fn
        (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.emptyTempEnvironment _)
        .stop .one held.relation ⟨held.counts, held.tied⟩ valid warm .nil (by rw [params]; exact .nil)
    have initial : TieHeld ids reserved 0 (RouteTie need noCode strings ghost.headed entry)
        world (Source.Model.leave s last) middle := ⟨rel, counts, tie⟩
    have stays : ∀ n, n < entry.sourceNext → (Source.Model.leave s last).Persistent (.heap n) := by
      rw [(Cast.returns (cast?_sound kind) source).1]
      exact old
    exact ⟨init, fn, target, middle, world, traces, named, defined, returns, grown, kept,
      initial, related, ok,
      RouteTie.markReady initial all (extension.trans grown) stays globals _, stays⟩

/-- Assemble all call stages by induction in the original dependency order. -/
theorem Ready.stages (runs : Run value order.units s last)
    (ready : Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program rt ids decls inits members pointers filled order) :
    InitializerOrder.Stages need noCode strings ghost entry entry program rt ids inits members value
      pointers filled order s last := by
  induction order generalizing pointers filled s with
  | done => cases runs; exact rfl
  | assign u r ih | fill u r ih =>
    simp only [InitializerOrder.units] at runs
    obtain ⟨first, rest⟩ := ready
    cases runs with
    | @cons _ _ _ _ marked _ source mark tail =>
      exact ⟨marked, ⟨_, _, mark, fun _ _ _ =>
        first.step meets framed all data contracts globals source, rfl⟩, ih tail rest⟩

end CertiLean.EndToEnd.NumberInit
