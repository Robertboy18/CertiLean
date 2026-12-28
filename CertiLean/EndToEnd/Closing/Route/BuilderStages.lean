module

public import CertiLean.EndToEnd.Closing.Route.CellBuilder

/-! # Running a checked sequence of closure builders at a common code map -/

@[expose] public section

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CellReplay.Stored

/-- The compiled initializer at its slot, with the source semantics of its own
partial applications. The claim may read only statics and previously filled cells. -/
def ReadyOver (b : CellReplay.Basis)
    (need : RouteConfig) (codes : Name → Value) (g : GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (u : CellUnit) : Prop :=
  ∃ (fn : Clight.Function) (own : List Closing.Input) (decl : Decl .impure),
    CellInitializer program decls u.calls inits u.cell fn u.code ∧
    decl.params.toList = [] ∧ decl.type = u.cell.2.1 ∧
    (own ⊆ members ∧ u.pointers ⊆ pointers ∧ u.cells ⊆ filled) ∧
    ∀ value : Name → SourceValue,
      (∀ c ∈ u.cells, GeneratedValueType (value c.1) c.2.1) →
      RouteWarmModuleCallRefinesAt codes g need base
        (b.layer u (Closing.tablesStored u.pointers u.cells value))
        (Closing.TablesWarm own program.input u.pointers u.cells value)
        program ids u.calls fn decl u.code

/-- The portable initializer certificate at its slot. -/
def Ready := ReadyOver CellReplay.portable

variable {need : RouteConfig} {codes : Name → Value} {g : GlobalInfo}
  {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
  {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
  {filled : List (Name × Expr × Clight.Ident × Clight.Ident)}

/-- Package the route certificate together with the kernel checks locating the initializer. -/
theorem readyOver (b : CellReplay.Basis)
    {input : Closing.Input} {own : List Closing.Input} {u : CellUnit}
    {init : Clight.Ident} {fn : Clight.Function} {decl : Decl .impure} {position index : Nat}
    (listed : inits[position]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? = some (init, .function (.internal fn)))
    (parameters : fn.parameters = [] ∧ decl.params.toList = [])
    (recorded : ∀ member ∈ own, member.declaration ∈ decls)
    (module : u.calls = own.map Closing.Input.declaration) (member : decl ∈ u.calls)
    (same : decl.name = u.cell.1 ∧ decl.type = u.cell.2.1 ∧ decl.value = .code u.code)
    (within : own ⊆ members ∧ u.pointers ⊆ pointers ∧ u.cells ⊆ filled)
    (refines : ∀ value : Name → SourceValue,
      (∀ c ∈ u.cells, GeneratedValueType (value c.1) c.2.1) →
      RouteWarmModuleCallRefinesAt codes g need base
        (b.layer u (Closing.tablesStored u.pointers u.cells value))
        (Closing.TablesWarm own input.program.input u.pointers u.cells value)
        input.program ids u.calls fn decl u.code) :
    ReadyOver b need codes g base input.program ids decls inits members pointers filled u := by
  have inside : ∀ d ∈ u.calls, d ∈ decls := by
    rw [module]
    exact List.forall_mem_map.mpr recorded
  exact ⟨fn, own, decl,
    ⟨⟨init, List.mem_of_getElem? listed, input.mem_program (List.mem_of_getElem? defined)
        (.internal (Program.isModuleInitializer_of_parameters_eq_nil parameters.1))⟩,
      parameters.1, ⟨decl, inside _ member, same.1, same.2.2⟩, inside⟩,
    parameters.2, same.2.1, within, refines⟩

/-- Package a module certificate with the ordinary primitive semantics. -/
theorem ready {input : Closing.Input} {own : List Closing.Input} {u : CellUnit}
    {init : Clight.Ident} {fn : Clight.Function} {decl : Decl .impure} {position index : Nat}
    (listed : inits[position]? = some (u.cell.1, init))
    (defined : input.evaluation.lowered.definitions[index]? = some (init, .function (.internal fn)))
    (parameters : fn.parameters = [] ∧ decl.params.toList = [])
    (recorded : ∀ member ∈ own, member.declaration ∈ decls)
    (module : u.calls = own.map Closing.Input.declaration) (member : decl ∈ u.calls)
    (same : decl.name = u.cell.1 ∧ decl.type = u.cell.2.1 ∧ decl.value = .code u.code)
    (within : own ⊆ members ∧ u.pointers ⊆ pointers ∧ u.cells ⊆ filled)
    (refines : ∀ value : Name → SourceValue,
      (∀ c ∈ u.cells, GeneratedValueType (value c.1) c.2.1) →
      RouteWarmModuleCallRefinesAt codes g need base
        (CellReplay.layer u (Closing.tablesStored u.pointers u.cells value))
        (Closing.TablesWarm own input.program.input u.pointers u.cells value)
        input.program ids u.calls fn decl u.code) :
    Ready need codes g base input.program ids decls inits members pointers filled u :=
  readyOver CellReplay.portable listed defined parameters recorded module member same within refines

/-- A certificate per initializer, in publication order. -/
def SequenceOver (b : CellReplay.Basis)
    (need : RouteConfig) (codes : Name → Value) (arities : CellUnit → GlobalInfo)
    (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List CellUnit → Prop
  | _, [] => True
  | prior, u :: rest =>
    ReadyOver b need codes (arities u) base program ids decls inits members pointers prior u ∧
    SequenceOver b need codes arities base program ids decls inits members pointers
      (prior ++ [u.cell]) rest

/-- A sequence of cells with ordinary source calls. -/
def Sequence := SequenceOver CellReplay.portable

/-- The source execution and its arities justify an initializer call
in every held world before the result is published. -/
theorem stepOver (b : CellReplay.Basis)
    {σ : Type} [CellReplay.Stored σ] {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {s last : σ} {u : CellUnit}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    {replay : CellReplay.Evaluator σ}
    (sound : ∀ ⦃u stored s t v⦄, replay u stored s = some (t, v) →
      Exec (b.machine u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
        (∀ a, a < start.sourceNext → (view t).Persistent (.heap a)) ∧
        ((∀ ⦃a o⦄, (view t).heap a = some o → a < (view t).next) →
          need.MarksFrom start.sourceNext [v] (view t)))
    (ran : replay u (Closing.tablesStored u.pointers u.cells value) (enter s) =
      some (last, value u.cell.1))
    (claim : ReadyOver b need codes (arities u) base program ids decls inits members pointers filled u) :
    ∀ ⦃reserved allocation memory⦄,
      CellStep need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
        (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled u
        (view s) (Source.Model.leave (view s) (view last)) reserved allocation memory := by
  obtain ⟨fn, own, decl, init, params, ty, ⟨ms, ps, cs⟩, claim⟩ := claim
  obtain ⟨name, named, defined⟩ := init.defined
  obtain ⟨executed, keptOld, allowed⟩ := sound ran
  rw [view_enter] at executed
  intro reserved allocation memory extension _ held valid tables typed
  have one := claim value (fun c inside => typed c (cs inside)) start heap [] (view s)
    (Source.Model.enter (view s)) (value u.cell.1) (view last) (by rw [params]; exact .nil)
    (by rw [params]; rfl) executed
  rw [params, ty] at one
  obtain ⟨target, middle, world, traces, returns, grown, kept, relation, ⟨counts, tied⟩,
    related, resultTyped⟩ :=
    one reserved allocation memory [] fn
      (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.emptyTempEnvironment _)
      .stop .one held.relation ⟨held.counts, held.tied⟩ valid (tables.subset ms ps cs) .nil
      (by rw [init.parameters]; exact .nil)
  have below : ∀ ⦃a o⦄, (Source.Model.leave (view s) (view last)).heap a = some o →
      a < (Source.Model.leave (view s) (view last)).next := by
    intro a o lookup
    rw [relation.sourceNext_eq]
    exact relation.heapAddressBelow lookup
  exact ⟨name, fn, target, middle, world, traces, named, defined, returns, grown, kept,
    ⟨relation, counts, tied⟩, related, resultTyped,
    (allowed below).markReady (extension.trans grown)
      (fun _ _ => relation.heapAddressBelow) globals, keptOld⟩

/-- Run one ordinary cell, keeping the caller heap and publication evidence. -/
theorem stepFor {σ : Type} [CellReplay.Stored σ] {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {s last : σ} {u : CellUnit}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    {replay : CellReplay.Evaluator σ}
    (sound : ∀ ⦃u stored s t v⦄, replay u stored s = some (t, v) →
      Exec (CellReplay.machineAt u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
        (∀ a, a < start.sourceNext → (view t).Persistent (.heap a)) ∧
        ((∀ ⦃a o⦄, (view t).heap a = some o → a < (view t).next) →
          need.MarksFrom start.sourceNext [v] (view t)))
    (ran : replay u (Closing.tablesStored u.pointers u.cells value) (enter s) =
      some (last, value u.cell.1))
    (claim : Ready need codes (arities u) base program ids decls inits members pointers filled u) :
    ∀ ⦃reserved allocation memory⦄,
      CellStep need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
        (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled u
        (view s) (Source.Model.leave (view s) (view last)) reserved allocation memory :=
  stepOver CellReplay.portable globals sound ran claim

/-- Each concrete source execution supplies the input to the corresponding Clight
certificate. Its checked heap supplies the bounds for marking the resulting closure. -/
theorem stagesOver (b : CellReplay.Basis)
    {σ : Type} [CellReplay.Stored σ] {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {state final : σ} {units : List CellUnit}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    {replay : CellReplay.Evaluator σ}
    (sound : ∀ ⦃u stored s t v⦄, replay u stored s = some (t, v) →
      Exec (b.machine u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
        (∀ a, a < start.sourceNext → (view t).Persistent (.heap a)) ∧
        ((∀ ⦃a o⦄, (view t).heap a = some o → a < (view t).next) →
          need.MarksFrom start.sourceNext [v] (view t)))
    (runs : CellReplay.Replayed replay value units state final)
    (claims : SequenceOver b need codes arities base program ids decls inits members pointers filled units) :
    CellStages need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
      (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled units
        (view state) (view final) := by
  induction runs generalizing filled with
  | nil => exact rfl
  | @cons u rest s last marked t ran mark _ ih =>
    rw [view_leave] at mark
    exact ⟨_, _, mark, stepOver b globals sound ran claims.1, ih claims.2⟩

/-- Replay evaluator steps with the ordinary source semantics. -/
theorem stagesFor {σ : Type} [CellReplay.Stored σ] {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {state final : σ} {units : List CellUnit}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    {replay : CellReplay.Evaluator σ}
    (sound : ∀ ⦃u stored s t v⦄, replay u stored s = some (t, v) →
      Exec (CellReplay.machineAt u (arities u) stored) .empty (view s) u.code (.returned v (view t)) ∧
        (∀ a, a < start.sourceNext → (view t).Persistent (.heap a)) ∧
        ((∀ ⦃a o⦄, (view t).heap a = some o → a < (view t).next) →
          need.MarksFrom start.sourceNext [v] (view t)))
    (runs : CellReplay.Replayed replay value units state final)
    (claims : Sequence need codes arities base program ids decls inits members pointers filled units) :
    CellStages need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
      (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled units
        (view state) (view final) :=
  stagesOver CellReplay.portable globals sound runs claims

/-- A primitive evaluator and its simulation at the primary call relation
used by every initializer certificate. -/
structure Leaf (σ : Type) [CellReplay.Stored σ] where
  basis : CellReplay.Basis
  eval : Bool → (Name → Option SourceValue) → CellReplay.Handler σ
  sound : ∀ (u : CellUnit) (g : GlobalInfo) (stored : Name → Option SourceValue),
    basis.Sound u g stored (eval u.externs.on stored)

/-- The ordinary primitive interpreter. -/
def ordinary {σ : Type} [CellReplay.Stored σ] : Leaf σ where
  basis := CellReplay.portable
  eval := CellReplay.primitiveAt
  sound _ _ _ := fun _ _ _ _ _ => CellReplay.primitiveAt_sound

/-- Replay and C simulation with the very same choice of primary calls. -/
theorem Leaf.stages {σ : Type} [CellReplay.Stored σ] (leaf : Leaf σ)
    {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {state final : σ} {units : List CellUnit} {fuel : Nat}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replayUsing leaf.eval start.sourceNext fuel arities) value units state final)
    (claims : SequenceOver leaf.basis need codes arities base program ids decls inits members pointers filled units) :
    CellStages need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
      (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled units
        (view state) (view final) :=
  stagesOver leaf.basis globals (fun _ _ _ _ _ ran =>
    let ⟨executed, kept, bounded⟩ := replayOver leaf.basis (leaf.sound _ _ _) ran
    ⟨executed, kept, fun _ => marksOfWidths all bounded kept⟩) runs claims

/-- Replay at ordinary primitive calls and the arities of each initializer. -/
theorem stages {σ : Type} [CellReplay.Stored σ] {start : BlockAllocation}
    {heap : CertiLean.Runtime.Heap} {state final : σ} {units : List CellUnit} {fuel : Nat}
    {value : Name → SourceValue} {arities : CellUnit → GlobalInfo}
    (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id = some block →
      block.toNat < start.targetNext.toNat)
    (runs : CellReplay.Replayed (replay start.sourceNext fuel arities) value units state final)
    (claims : Sequence need codes arities base program ids decls inits members pointers filled units) :
    CellStages need codes (RouteStrings program) (MpzGhost.withMalloc start heap) start start program
      (base (MpzGhost.withMalloc start heap).headed) ids inits members pointers value filled units
        (view state) (view final) :=
  ordinary.stages all globals runs claims

end CertiLean.EndToEnd.CellBuilder
