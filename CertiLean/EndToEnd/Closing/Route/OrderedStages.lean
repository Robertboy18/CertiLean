import CertiLean.EndToEnd.Closing.Route.Order
import CertiLean.EndToEnd.Closing.Route.MarkBounds
import CertiLean.EndToEnd.Closing.Route.BuilderStages

/-! # Replay of direct and lazy initializers in a heap with static closures -/

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Each initializer uses its module’s declared arities. Both direct globals and once
cells become available only after their calls. -/
def Ordered (need : RouteConfig) (codes : Name → Value)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input) :
    List (Name × Clight.Ident) → List (Name × Expr × Clight.Ident × Clight.Ident) →
      InitializerOrder → Prop
  | _, _, .done => True
  | pointers, prior, .assign u rest =>
    Ready need codes (GlobalInfo.ofDecls u.calls) base program ids decls inits members pointers prior u ∧
    Ordered need codes base program ids decls inits members (pointers ++ [u.pointer]) prior rest
  | pointers, prior, .fill u rest =>
    Ready need codes (GlobalInfo.ofDecls u.calls) base program ids decls inits members pointers prior u ∧
    Ordered need codes base program ids decls inits members pointers (prior ++ [u.cell]) rest

/-- Ordinary ordered replay with an additional check of the pre-publication heap.
Only static objects can introduce code pointers in this route. -/
def orderedReplay (start fuel : Nat) : CellReplay.Evaluator :=
  fun u stored state => do
    let (last, v) ← CellReplay.body u stored
      (CellReplay.invoke u stored (max fuel u.calls.length)) state u.code
    if (List.range start).all (fun a => CellReplay.persistent last (.heap a)) &&
        widths last.heap fuel v then some (last, v) else none

/-- One checked initializer executes at the arities of its recorded declarations.
The original objects stay persistent and the reachable closure fields fit in C. -/
theorem orderedReplay_sound {start fuel : Nat} {u : CellUnit} {stored : Name → Option SourceValue}
    {s t : CertiLean.Runtime.State} {v : SourceValue}
    (ran : orderedReplay start fuel u stored s = some (t, v)) :
    Exec (CellReplay.machine u stored) .empty s u.code (.returned v t) ∧
      (∀ a, a < start → t.Persistent (.heap a)) ∧ widths t.heap fuel v = true := by
  obtain ⟨⟨_, _⟩, executed, check⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at check
  split at check <;> try contradiction
  rename_i ok
  cases check
  obtain ⟨old, bounded⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨CellReplay.body_sound (CellReplay.invoke_sound _) executed, fun _ below =>
    CellReplay.persistent_sound (List.all_eq_true.mp old _ (List.mem_range.mpr below)), bounded⟩

/-- The witnessed evaluations and source publication walks are actual source runs. -/
theorem orderedSource {start fuel : Nat} {units : List CellUnit}
    {state final : CertiLean.Runtime.State} {value : Name → SourceValue}
    (runs : CellReplay.Replayed (orderedReplay start fuel) value units state final) :
    InitializersRun value units state final := by
  induction runs with
  | nil => exact .nil
  | cons ran mark _ ih => exact .cons (orderedReplay_sound ran).1 mark ih

/-- A successful replay supplies the concrete state for each initializer's certificate,
including the marking bounds needed with a nonempty code map. -/
theorem orderedStages {need : RouteConfig} {codes : Name → Value}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {start : BlockAllocation} {heap : CertiLean.Runtime.Heap} {fuel : Nat}
    {state final : CertiLean.Runtime.State} {order : InitializerOrder} {value : Name → SourceValue}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (orderedReplay start.sourceNext fuel) value order.units state final)
    (claims : Ordered need codes base program ids decls inits members pointers filled order) :
    InitializerOrder.Stages need codes (RouteStrings program) (MpzGhost.withMalloc start heap)
      start start program (contractArrayRuntimeOver (base (MpzGhost.withMalloc start heap).headed)
        (MpzGhost.withMalloc start heap).headed) ids inits members value pointers filled order
        state final := by
  have sound : ∀ ⦃u stored s t v⦄, orderedReplay start.sourceNext fuel u stored s = some (t, v) →
      Exec (CellReplay.machineAt u (GlobalInfo.ofDecls u.calls) stored) .empty s u.code
        (.returned v t) ∧
        (∀ a, a < start.sourceNext → t.Persistent (.heap a)) ∧
        ((∀ ⦃a o⦄, t.heap a = some o → a < t.next) → need.MarksFrom start.sourceNext [v] t) := by
    intro u stored s t v ran
    obtain ⟨executed, kept, bounded⟩ := orderedReplay_sound ran
    exact ⟨executed, kept, fun _ => marksOfWidths all bounded kept⟩
  induction order generalizing state pointers filled with
  | done =>
    cases runs
    exact rfl
  | assign u r ih | fill u r ih =>
    simp only [InitializerOrder.units] at runs
    obtain ⟨first, rest⟩ := claims
    cases runs with
    | @cons _ _ _ _ marked _ ran mark tail =>
      have one : CellReplay.Replayed (orderedReplay start.sourceNext fuel) value [u] state marked :=
        .cons ran mark .nil
      exact ⟨marked, stagesFor (arities := fun u => GlobalInfo.ofDecls u.calls) (decls := decls)
        globals sound one ⟨first, trivial⟩, ih tail rest⟩

end CertiLean.EndToEnd.CellBuilder
