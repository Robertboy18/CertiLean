/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.Constants

/-!
# Initializers in dependency order

A direct assignment may read a once cell. Its initializer can in turn read an earlier
direct assignment. Each step here uses its own storage operation and sees only the
prefix already evaluated. The two disjoint tables grow independently.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EndToEnd

/-- Calls of direct initializers and cold reads of once cells, in execution order. -/
inductive InitializerOrder where
  | done
  | assign (unit : CellUnit) (rest : InitializerOrder)
  | fill (unit : CellUnit) (rest : InitializerOrder)

namespace InitializerOrder

/-- The source uses the same initializer semantics for both kinds of store. -/
def units : InitializerOrder → List CellUnit
  | .done => []
  | .assign u r | .fill u r => u :: r.units

/-- The direct slots, in the order in which they become readable. -/
def assignments : InitializerOrder → List CellUnit
  | .done => []
  | .assign u r => u :: r.assignments
  | .fill _ r => r.assignments

/-- The once cells, in the order in which they become warm. -/
def cells : InitializerOrder → List CellUnit
  | .done => []
  | .assign _ r => r.cells
  | .fill u r => u :: r.cells

/-- Each call must be proved with just the tables established by earlier calls. -/
def Ready (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input) :
    List (Name × Clight.Ident) → List (Name × Expr × Clight.Ident × Clight.Ident) →
      InitializerOrder → Prop
  | _, _, .done => True
  | pointers, filled, .assign u r =>
      CellReady good program runtime ids decls inits members pointers filled u ∧
      Ready good program runtime ids decls inits members (pointers ++ [u.pointer]) filled r
  | pointers, filled, .fill u r =>
      CellReady good program runtime ids decls inits members pointers filled u ∧
      Ready good program runtime ids decls inits members pointers (filled ++ [u.cell]) r

/-- The actual Clight calls and their stores, chained at the same intermediate memories. -/
def Called (program : CheckedProgram) (runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    InitializerOrder → Memory.State → Memory.State → Prop
  | .done, m, last => m = last
  | .assign u r, m, last =>
      ∃ next, ConstantsCalled program runtime inits value [u.pointer] m next ∧
        Called program runtime inits value r next last
  | .fill u r, m, last =>
      ∃ next, InitializersCalled program runtime inits value [u.cell] m next ∧
        Called program runtime inits value r next last

/-- A global of an earlier or later cell cannot be the slot just filled. -/
private theorem separate {α : Type} {before rest : List α} {current other : α}
    {names : α → List Clight.Ident}
    (disjoint : ((before ++ current :: rest).flatMap names).Nodup)
    (inside : other ∈ before ∨ other ∈ rest) {i j : Clight.Ident}
    (hi : i ∈ names other) (hj : j ∈ names current) : i ≠ j := by
  rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at disjoint
  rcases inside with h | h
  · exact disjoint.2.2 _ (List.mem_flatMap.mpr ⟨other, h, hi⟩) _ (List.mem_append_left _ hj)
  · exact fun eq => (List.nodup_append.mp disjoint.2.1).2.2 _ hj _
      (List.mem_flatMap.mpr ⟨other, h, hi⟩) eq.symm

/-- Inserting an element after the prefix preserves the disjointness required
for a singleton step, since deleting the suffix cannot introduce duplicates. -/
private theorem prefixNodup {α : Type} {before rest : List α} {current : α}
    {names : α → List Clight.Ident}
    (all : ((before ++ current :: rest).flatMap names).Nodup) :
    ((before ++ [current]).flatMap names).Nodup := by
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at all
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    using (List.nodup_append.mp all).1

/-- Calls in either order preserve the source objects of the initial world, the heap
relation and both tables. Every later direct slot stays writable and every later once
cell stays cold until its own turn. -/
theorem run {need : RouteConfig} {strings : Prop} {ghost : MpzGhost} {entry : BlockAllocation}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {order : InitializerOrder}
    {value : Name → SourceValue} {reserved : Block → Prop} {start allocation : BlockAllocation}
    {state final : CertiLean.Runtime.State} {memory : Memory.State}
    (framed : ghost.Framed) (all : need.MarksAll)
    (runs : InitializersRun value order.units state final)
    (ready : Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program runtime ids decls inits members pointers filled order)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id =
      some block → block.toNat < start.targetNext.toNat)
    (unique : ((pointers ++ order.assignments.map CellUnit.pointer).map Prod.snd).Nodup)
    (types : ∀ unit ∈ order.assignments, ∀ member ∈ members, ∀ info,
      Direct.requireFunction member.directContext unit.cell.1 = .ok info →
        info.signature.type = unit.cell.2.1)
    (distinct : ((filled ++ order.cells.map (·.cell)).flatMap fun c => [c.2.2.1, c.2.2.2]).Nodup)
    (apart : ∀ p ∈ pointers ++ order.assignments.map CellUnit.pointer,
      ∀ c ∈ filled ++ order.cells.map (·.cell), p.2 ≠ c.2.2.1 ∧ p.2 ≠ c.2.2.2)
    (typed : ∀ c ∈ filled, GeneratedValueType (value c.1) c.2.1)
    (extension : start.Extends allocation)
    (old : ∀ address, address < start.sourceNext → state.Persistent (.heap address))
    (held : TieHeld ids reserved 0 (RouteTie need noCode strings ghost.headed entry)
      allocation state memory)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : ∀ member ∈ members, (StaticValues.mk pointers value).PlacedAt member.directContext
      program.input reserved allocation memory)
    (warm : (cellTable filled value).ColdOrWarm program.input (fun n => some (value n))
      reserved allocation memory)
    (slots : ConstantSlots program.input reserved order.assignments value memory)
    (cold : ∀ unit ∈ order.cells, GeneratedValueType (value unit.cell.1) unit.cell.2.1 →
      (cellTable [unit.cell] value).ColdOrWarm program.input (fun _ => none) reserved allocation
        memory) :
    ∃ world last,
      Called program runtime inits value order memory last ∧
      TieHeld ids reserved 0 (RouteTie need noCode strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      ∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1 := by
  induction order generalizing state pointers filled allocation memory with
  | done =>
    cases runs
    exact ⟨allocation, memory, rfl, held, valid, by
      simpa [assignments, cells] using
        (show Closing.TablesWarm members program.input pointers filled value reserved allocation
          memory from ⟨placed, warm.warm⟩), by simpa [cells] using typed⟩
  | assign u r ih =>
    simp only [units] at runs
    simp only [assignments, cells, List.map_cons] at unique types distinct apart slots cold
    obtain ⟨first, rest⟩ := ready
    cases runs with
    | @cons _ _ _ _ marked _ source mark tail =>
      have one : InitializersRun value [u] state marked := .cons source mark .nil
      have oneUnique : ((pointers ++ [u.pointer]).map Prod.snd).Nodup := by
        rw [List.map_append, List.map_cons, ← List.singleton_append,
          ← List.append_assoc] at unique
        rw [List.map_append, List.map_singleton]
        exact (List.nodup_append.mp unique).1
      have separateU := apart u.pointer (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨world, m, grown, called, next, valid', placed', old', frame⟩ :=
        one.assignments framed all (members := members) (pointers := pointers) (filled := filled)
          (declarations := decls) (inits := inits) (program := program) (runtime := runtime)
          ⟨first, trivial⟩ globals oneUnique (by
            intro v hv
            have := List.mem_singleton.mp hv
            subst v
            exact types u List.mem_cons_self)
          extension old held valid placed warm typed
          (by
            intro v hv c hc
            have := List.mem_singleton.mp hv
            subst v
            exact separateU c (List.mem_append_left _ hc))
          (by
            intro v hv
            have := List.mem_singleton.mp hv
            subst v
            exact slots u List.mem_cons_self)
      have earlier := ConstantSlots.keepCells warm grown frame (by
        intro v hv c hc
        have := List.mem_singleton.mp hv
        subst v
        exact separateU c (List.mem_append_left _ hc))
      have later : ConstantSlots program.input reserved r.assignments value m := by
        intro v hv ok
        obtain ⟨b, sym, res, access⟩ := slots v (List.mem_cons_of_mem _ hv) ok
        have agree := frame.agrees b ⟨res, by
          intro w hw same
          have := List.mem_singleton.mp hw
          subst w
          have eq := (Global.ofProgram_symbolsDistinct program.input).injective _ _ _ same sym
          rw [List.map_append, List.map_cons] at unique
          exact (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
            (eq ▸ List.mem_map_of_mem (List.mem_map_of_mem hv))⟩
        exact ⟨b, sym, res, ((agree.validAccess _ _ _).symm.trans access)⟩
      have pending := fun v (hv : v ∈ r.cells) ok =>
        ConstantSlots.keepCells (cold v hv ok) grown frame (by
          intro w hw c hc
          have := List.mem_singleton.mp hw
          subst w
          have := List.mem_singleton.mp hc
          subst c
          exact separateU v.cell (List.mem_append_right _ (List.mem_map_of_mem hv)))
      obtain ⟨out, last, calls, held', good, tables, result⟩ :=
        ih tail rest (by rw [List.append_assoc]; exact unique)
          (fun v h => types v (List.mem_cons_of_mem _ h)) distinct
          (by rw [List.append_assoc]; exact apart) typed (extension.trans grown) old' next valid'
          placed' earlier later pending
      refine ⟨out, last, ⟨m, called, calls⟩, held', good, ?_, result⟩
      rw [List.append_assoc] at tables
      exact tables
  | fill u r ih =>
    simp only [units] at runs
    simp only [assignments, cells, List.map_cons] at unique types distinct apart slots cold
    obtain ⟨first, rest⟩ := ready
    cases runs with
    | @cons _ _ _ _ marked _ source mark tail =>
      have one : InitializersRun value [u] state marked := .cons source mark .nil
      -- The proof of the initializer also preserves the persistent initial objects.
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, stays⟩ :=
        first.run (start := start) source old held valid ⟨placed, warm.warm⟩ typed
      have oneDistinct := prefixNodup distinct
      obtain ⟨world, m, grown, called, next, valid', placed', warm', frame, typed'⟩ :=
        one.called_after framed all (members := members) (pointers := pointers) (filled := filled)
          (declarations := decls) (inits := inits) (program := program) (runtime := runtime)
          ⟨first, trivial⟩ globals oneDistinct (by
            intro p hp v hv
            have := List.mem_singleton.mp hv
            subst v
            exact apart p (List.mem_append_left _ hp) u.cell
              (List.mem_append_right _ List.mem_cons_self))
          typed extension old held valid placed warm (by
            intro v hv
            have := List.mem_singleton.mp hv
            subst v
            exact cold u List.mem_cons_self)
      have preserved : ∀ {i b}, (Global.ofProgram program.input).findSymbol i = some b →
          reserved b → i ≠ u.cell.2.2.1 → i ≠ u.cell.2.2.2 → memory.AgreesAt m b := by
        intro i b sym res h₁ h₂
        refine frame.agrees b ⟨res, fun a h => ?_⟩
        simp only [List.map_singleton, List.mem_singleton] at h
        subst a
        have inj := (Global.ofProgram_symbolsDistinct program.input).injective
        exact ⟨fun eq => h₁ (inj _ _ _ sym eq), fun eq => h₂ (inj _ _ _ sym eq)⟩
      have later : ConstantSlots program.input reserved r.assignments value m := by
        intro v hv ok
        obtain ⟨b, sym, res, access⟩ := slots v hv ok
        have ne := apart v.pointer (List.mem_append_right _ (List.mem_map_of_mem hv))
          u.cell (List.mem_append_right _ List.mem_cons_self)
        exact ⟨b, sym, res, (((preserved sym res ne.1 ne.2).validAccess _ _ _).symm.trans access)⟩
      have pending : ∀ v ∈ r.cells, GeneratedValueType (value v.cell.1) v.cell.2.1 →
          (cellTable [v.cell] value).ColdOrWarm program.input (fun _ => none) reserved world m := by
        intro v hv ok
        have initial := cold v (List.mem_cons_of_mem _ hv) ok
        refine initial.transport_of_agrees grown ?_
        intro name listed slot flag slotSym flagSym
        obtain ⟨slot', flag', sym', res, flagSym', inside, -⟩ := initial name listed
        obtain rfl := Option.some.inj (slotSym.symm.trans sym')
        obtain rfl := Option.some.inj (flagSym.symm.trans flagSym')
        obtain rfl := List.mem_singleton.mp listed
        have ne := @separate _ _ _ _ v.cell _ distinct (.inr (List.mem_map_of_mem hv))
        exact ⟨preserved slotSym res (ne (by simp) (by simp)) (ne (by simp) (by simp)),
          preserved flagSym inside (ne (by simp) (by simp)) (ne (by simp) (by simp))⟩
      obtain ⟨out, last, calls, held', good, tables, result⟩ :=
        ih tail rest unique types (by rw [List.append_assoc]; exact distinct)
          (by rw [List.append_assoc]; exact apart) typed' (extension.trans grown)
          (fun a lt => mark.preserves_persistent (stays a lt)) next valid' placed' warm' later pending
      rw [List.append_assoc] at tables result
      exact ⟨out, last, ⟨m, called, calls⟩, held', good, tables, result⟩

end InitializerOrder
end CertiLean.CompCert.V318.Concrete.Runtime
