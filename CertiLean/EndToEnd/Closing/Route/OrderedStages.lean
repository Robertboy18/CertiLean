module

public import CertiLean.EndToEnd.Closing.Route.BuilderStages
public import CertiLean.EndToEnd.Closing.Route.Order

/-! # Replay of direct and lazy initializers that read or build closures -/

@[expose] public section

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CellReplay.Stored

/-- Each initializer uses the arities of its own partial applications. Both direct globals and once
cells become available only after their calls. -/
def OrderedOver (b : CellReplay.Basis)
    (need : RouteConfig) (codes : Name → Value) (arities : CellUnit → GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input) :
    List (Name × Clight.Ident) → List (Name × Expr × Clight.Ident × Clight.Ident) →
      InitializerOrder → Prop
  | _, _, .done => True
  | pointers, prior, .assign u rest =>
    ReadyOver b need codes (arities u) base program ids decls inits members pointers prior u ∧
    OrderedOver b need codes arities base program ids decls inits members (pointers ++ [u.pointer]) prior rest
  | pointers, prior, .fill u rest =>
    ReadyOver b need codes (arities u) base program ids decls inits members pointers prior u ∧
    OrderedOver b need codes arities base program ids decls inits members pointers (prior ++ [u.cell]) rest

/-- Direct globals and once cells in the portable source model. -/
def Ordered := OrderedOver CellReplay.portable

/-- At the arities of the declarations, a replay is a run of the initializers in the source. -/
theorem orderedSource {σ : Type} [CellReplay.Stored σ] {start fuel : Nat} {units : List CellUnit}
    {state final : σ} {value : Name → SourceValue}
    (runs : CellReplay.Replayed (replay start fuel fun u => GlobalInfo.ofDecls u.calls) value units
      state final) :
    InitializersRun value units (view state) (view final) := by
  induction runs with
  | nil => exact .nil
  | cons ran mark _ ih =>
    have executed := (replay_sound ran).1
    rw [view_enter] at executed
    rw [view_leave] at mark
    exact .cons executed mark ih

/-- A successful replay supplies the concrete state for each initializer's certificate,
including the marking bounds needed with a nonempty code map. -/
theorem Leaf.orderedStages {σ : Type} [CellReplay.Stored σ] (leaf : Leaf σ)
    {need : RouteConfig} {codes : Name → Value}
    {arities : CellUnit → GlobalInfo}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {start : BlockAllocation} {heap : CertiLean.Runtime.Heap} {fuel : Nat}
    {state final : σ} {order : InitializerOrder} {value : Name → SourceValue}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replayUsing leaf.eval start.sourceNext fuel arities) value order.units state final)
    (claims : OrderedOver leaf.basis need codes arities base program ids decls inits members pointers filled order) :
    InitializerOrder.Stages need codes (RouteStrings program) (MpzGhost.withMalloc start heap)
      start start program (base (MpzGhost.withMalloc start heap).headed) ids inits members value pointers filled order
        (view state) (view final) := by
  induction order generalizing state pointers filled with
  | done =>
    cases runs
    exact rfl
  | assign u r ih | fill u r ih =>
    simp only [InitializerOrder.units] at runs
    obtain ⟨first, rest⟩ := claims
    cases runs with
    | @cons _ _ _ _ marked _ ran mark tail =>
      exact ⟨view marked, leaf.stages (decls := decls) all globals (.cons ran mark .nil) ⟨first, trivial⟩,
        ih tail rest⟩

/-- With ordinary primitives every order uses its original sequence of calls. -/
theorem orderedStages {σ : Type} [CellReplay.Stored σ] {need : RouteConfig} {codes : Name → Value}
    {arities : CellUnit → GlobalInfo}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {start : BlockAllocation} {heap : CertiLean.Runtime.Heap} {fuel : Nat}
    {state final : σ} {order : InitializerOrder} {value : Name → SourceValue}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replay start.sourceNext fuel arities) value order.units state final)
    (claims : Ordered need codes arities base program ids decls inits members pointers filled order) :
    InitializerOrder.Stages need codes (RouteStrings program) (MpzGhost.withMalloc start heap)
      start start program (base (MpzGhost.withMalloc start heap).headed) ids inits members value pointers filled order
        (view state) (view final) :=
  ordinary.orderedStages all globals runs claims

end CertiLean.EndToEnd.CellBuilder
