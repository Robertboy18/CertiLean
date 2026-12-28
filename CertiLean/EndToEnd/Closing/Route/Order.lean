/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Constants

/-!
# Initializers in dependency order

A direct assignment may read a once cell. Its initializer can in turn read an earlier
direct assignment. Each step here uses its own storage operation and sees only the
prefix already evaluated. The two disjoint tables grow independently.
-/

@[expose] public section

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

section

variable {need : RouteConfig} {strings : Prop} {ghost : MpzGhost} {entry : BlockAllocation}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {order : InitializerOrder}
    {value : Name → SourceValue} {reserved : Block → Prop} {start allocation : BlockAllocation}
    {state final : CertiLean.Runtime.State} {memory : Memory.State}

/-- One initializer has a C execution for every source return at this world. -/
def FirstCell (need : RouteConfig) (codes : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry start : BlockAllocation) (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident))
    (value : Name → SourceValue) (reserved : Block → Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) (u : CellUnit) : Prop :=
  ∀ last, Exec (CertiLean.Runtime.model
    (((Source.Model.routePrims u.externs u.smallTags).withWarmCells
      (Closing.tablesStored u.pointers u.cells value)).closeCalls u.calls)) .empty
      (Source.Model.enter state) u.code (.returned (value u.cell.1) last) →
    CellStep need codes strings ghost entry start program runtime ids inits members pointers
      value filled u state (Source.Model.leave state last) reserved allocation memory

/-- A source-state-indexed certificate for each initializer, with exactly the tables
already published at that step. The code pointers remain fixed throughout startup. -/
def Stages (need : RouteConfig) (codes : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry start : BlockAllocation) (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (inits : List (Name × Clight.Ident))
    (members : List Closing.Input) (value : Name → SourceValue) :
    List (Name × Clight.Ident) → List (Name × Expr × Clight.Ident × Clight.Ident) →
      InitializerOrder → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  | _, _, .done, s, t => s = t
  | pointers, filled, .assign u r, s, t =>
      ∃ mid, CellStages need codes strings ghost entry start program runtime ids inits members
        pointers value filled [u] s mid ∧
        Stages need codes strings ghost entry start program runtime ids inits members value
          (pointers ++ [u.pointer]) filled r mid t
  | pointers, filled, .fill u r, s, t =>
      ∃ mid, CellStages need codes strings ghost entry start program runtime ids inits members
        pointers value filled [u] s mid ∧
        Stages need codes strings ghost entry start program runtime ids inits members value
          pointers (filled ++ [u.cell]) r mid t

/-- Startup may use a dedicated runtime for the first cell. All later calls use
the reader's ordinary runtime, with the very memory left by that first call. -/
def Started (program : CheckedProgram) (first runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue)
    (order : InitializerOrder) (memory last : Memory.State) : Prop :=
  match order with
  | .fill u r => ∃ m, InitializersCalled program first inits value [u.cell] memory m ∧
      r.Called program runtime inits value m last
  | o => o.Called program runtime inits value memory last

/-- A common runtime gives the ordinary chain of calls. -/
theorem Started.uniform {last : Memory.State}
    (h : Started program runtime runtime inits value order memory last) :
    order.Called program runtime inits value memory last := by
  cases order <;> exact h

/-- The first lazy initializer may have a certificate only at the initial
world, as when it uses a decimal literal from a known program global. -/
def LaunchWith (need : RouteConfig) (codes : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry start : BlockAllocation) (program : CheckedProgram) (first runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (inits : List (Name × Clight.Ident))
    (members : List Closing.Input) (value : Name → SourceValue)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (order : InitializerOrder)
    (state final : CertiLean.Runtime.State) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  match order with
  | .fill u r =>
      ∃ mid, CellLaunch need codes strings ghost entry start program first ids inits members
        pointers value reserved allocation memory filled [u] state mid ∧
        Stages need codes strings ghost entry start program runtime ids inits members value
          pointers (filled ++ [u.cell]) r mid final
  | o => Stages need codes strings ghost entry start program runtime ids inits members value
      pointers filled o state final

/-- Use the same runtime for the initial cell and all later calls. -/
def Launch (need : RouteConfig) (codes : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry start : BlockAllocation) (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (inits : List (Name × Clight.Ident))
    (members : List Closing.Input) (value : Name → SourceValue)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (order : InitializerOrder)
    (state final : CertiLean.Runtime.State) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  LaunchWith need codes strings ghost entry start program runtime runtime ids inits members
    value pointers filled order state final reserved allocation memory

/-- A uniform sequence may launch at the supplied world. -/
theorem Stages.launch {codes : Name → Value}
    (steps : Stages need codes strings ghost entry start program runtime ids inits members
      value pointers filled order state final) :
    Launch need codes strings ghost entry start program runtime ids inits members
      value pointers filled order state final reserved allocation memory := by
  cases order with
  | fill u r =>
    obtain ⟨mid, head, tail⟩ := steps
    exact ⟨mid, head.launch, tail⟩
  | _ => exact steps

/-- The first call at the current world and the stages of the later calls launch the sequence, at
every code map. -/
theorem FirstCell.launch {codes : Name → Value} {u : CellUnit}
    {rest : InitializerOrder} {last marked : CertiLean.Runtime.State}
    (first : FirstCell need codes strings ghost entry start program runtime ids inits members pointers
      filled value reserved allocation state memory u)
    (source : Exec (CertiLean.Runtime.model
      (((Source.Model.routePrims u.externs u.smallTags).withWarmCells
        (Closing.tablesStored u.pointers u.cells value)).closeCalls u.calls)) .empty
        (Source.Model.enter state) u.code (.returned (value u.cell.1) last))
    (mark : CertiLean.Runtime.MarkCell (value u.cell.1) (Source.Model.leave state last) marked)
    (later : Stages need codes strings ghost entry start program runtime ids inits members value
      pointers (filled ++ [u.cell]) rest marked final) :
    Launch need codes strings ghost entry start program runtime ids inits members value
      pointers filled (.fill u rest) state final reserved allocation memory :=
  ⟨marked, ⟨_, _, mark, first _ source, rfl⟩, later⟩

/-- Closure-free initializer certificates provide the stages for every source run. -/
theorem Ready.stages (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id =
      some block → block.toNat < start.targetNext.toNat)
    (runs : InitializersRun value order.units state final)
    (ready : Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program runtime ids decls inits members pointers filled order) :
    Stages need noCode strings ghost entry start program runtime ids inits members value
      pointers filled order state final := by
  induction order generalizing pointers filled state with
  | done =>
    cases runs
    exact rfl
  | assign u r ih | fill u r ih =>
    simp only [units] at runs
    obtain ⟨first, rest⟩ := ready
    cases runs with
    | @cons _ _ _ _ marked _ source mark tail =>
      have one : InitializersRun value [u] state marked := .cons source mark .nil
      exact ⟨marked, one.stages all (declarations := decls) ⟨first, trivial⟩ globals,
        ih tail rest⟩

/-- Execute each lazy slot with a proved publication walk. The first
call may use a dedicated runtime. Direct assignments retain their
ordinary semantics. -/
def CalledWith (method : CellWalk need) (program : CheckedProgram) (runtime : Runtime.Interface)
    (inits : List (Name × Clight.Ident)) (value : Name → SourceValue) :
    Runtime.Interface → InitializerOrder → Memory.State → Memory.State → Prop
  | _, .done, m, last => m = last
  | _, .assign u r, m, last =>
    ∃ next, ConstantsCalled program runtime inits value [u.pointer] m next ∧
      CalledWith method program runtime inits value runtime r next last
  | first, .fill u r, m, last =>
    ∃ next, method.Called program first inits value [u.cell] m next ∧
      CalledWith method program runtime inits value runtime r next last

/-- Launch a sequence with the chosen walk. Only the head may depend
on the current allocation and memory. -/
def LaunchUsing (method : CellWalk need) (codes : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (entry start : BlockAllocation) (program : CheckedProgram)
    (runtime : Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (value : Name → SourceValue) :
    Runtime.Interface → List (Name × Clight.Ident) →
      List (Name × Expr × Clight.Ident × Clight.Ident) → InitializerOrder →
      CertiLean.Runtime.State → CertiLean.Runtime.State →
      (Block → Prop) → BlockAllocation → Memory.State → Prop
  | _, _, _, .done, s, t, _, _, _ => s = t
  | _, pointers, filled, .assign u r, s, t, _, _, _ =>
    ∃ mid, CellStages need codes strings ghost entry start program runtime ids inits members
        pointers value filled [u] s mid ∧
      ∀ ⦃reserve w m⦄, LaunchUsing method codes strings ghost entry start program runtime ids
        inits members value runtime (pointers ++ [u.pointer]) filled r mid t reserve w m
  | first, pointers, filled, .fill u r, s, t, reserve, w, m =>
    ∃ mid, method.Launch codes strings ghost entry start program first ids inits members
        pointers value reserve w m filled [u] s mid ∧
      ∀ ⦃reserve w m⦄, LaunchUsing method codes strings ghost entry start program runtime ids
        inits members value runtime pointers (filled ++ [u.cell]) r mid t reserve w m

/-- A launch with the original walk satisfies the parametric statement. -/
theorem LaunchWith.ordinary {codes : Name → Value} {first : Runtime.Interface}
    (stages : LaunchWith need codes strings ghost entry start program first runtime ids inits
      members value pointers filled order state final reserved allocation memory) :
    LaunchUsing (CellWalk.ordinary need) codes strings ghost entry start program runtime ids
      inits members value first pointers filled order state final reserved allocation memory := by
  induction order generalizing first pointers filled state reserved allocation memory with
  | done => exact stages
  | assign u r ih =>
    obtain ⟨mid, step, rest⟩ := stages
    exact ⟨mid, step, fun _ _ _ => ih rest.launch⟩
  | fill u r ih =>
    obtain ⟨mid, step, rest⟩ := stages
    exact ⟨mid, step.ordinary, fun _ _ _ => ih rest.launch⟩

/-- Extra source checks do not change the sequence of ordinary stores. -/
theorem CalledWith.project {method : CellWalk need}
    {first : Runtime.Interface} {last : Memory.State}
    (calls : CalledWith method program runtime inits value first order memory last)
    (same : method.memory = MarkCellMemory) :
    Started program first runtime inits value order memory last := by
  induction order generalizing memory first with
  | done => exact calls
  | assign u r ih =>
    obtain ⟨m, call, rest⟩ := calls
    exact ⟨m, call, (ih rest).uniform⟩
  | fill u r ih =>
    obtain ⟨m, call, rest⟩ := calls
    exact ⟨m, call.project same, (ih rest).uniform⟩

/-- Project the original call and store chain when every walk is ordinary. -/
theorem CalledWith.ordinary {first : Runtime.Interface} {last : Memory.State}
    (calls : CalledWith (CellWalk.ordinary need) program runtime inits value first order memory last) :
    Started program first runtime inits value order memory last :=
  calls.project rfl

/-- Name of the last publication, if the final action is a lazy slot.
No memory fact is projected through a later initializer. -/
def finalCell? : InitializerOrder → Option Name
  | .done => none
  | .assign _ rest => rest.finalCell?
  | .fill u rest => match rest with
    | .done => some u.cell.1
    | _ => rest.finalCell?

/-- Keep the before and after facts of the final publication in addition
to the original frame, slot contents and typing properties. -/
theorem runStagesPublished {method : CellWalk need} {codes : Name → Value} {boot : Runtime.Interface}
    (framed : ghost.Framed)
    (stages : LaunchUsing method codes strings ghost entry start program runtime ids inits
      members value boot pointers filled order state final reserved allocation memory)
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
    (held : TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry)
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
      CalledWith method program runtime inits value boot order memory last ∧
      TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      (∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1) ∧
      (order = .done → world = allocation ∧ last = memory) ∧
      (∀ n, order.finalCell? = some n → method.Published ids reserved
        (RouteTie need codes strings ghost.headed entry) program.input (value n)
        world final last) ∧
      ∀ id block, (Global.ofProgram program.input).findSymbol id = some block → reserved block →
        (∀ u ∈ order.assignments, id ≠ u.pointer.2) →
        (∀ u ∈ order.cells, id ≠ u.cell.2.2.1 ∧ id ≠ u.cell.2.2.2) →
        memory.AgreesAt last block := by
  induction order generalizing state pointers filled allocation memory boot with
  | done =>
    have eq : state = final := stages
    subst final
    exact ⟨allocation, memory, rfl, held, valid, by
      simpa [assignments, cells] using
        (show Closing.TablesWarm members program.input pointers filled value reserved allocation
          memory from ⟨placed, warm.warm⟩), by simpa [cells] using typed,
      fun _ => ⟨rfl, rfl⟩, fun _ => nofun, fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | assign u r ih =>
    simp only [assignments, cells, List.map_cons] at unique types distinct apart slots cold
    obtain ⟨marked, step, tail⟩ := stages
    have one : AssignmentStages need codes strings ghost entry start program runtime ids inits
        members filled value pointers [u] state marked := ⟨marked, step, rfl⟩
    have oneUnique : ((pointers ++ [u.pointer]).map Prod.snd).Nodup := by
      rw [List.map_append, List.map_cons, ← List.singleton_append,
        ← List.append_assoc] at unique
      rw [List.map_append, List.map_singleton]
      exact (List.nodup_append.mp unique).1
    have separateU := apart u.pointer (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨world, m, grown, called, next, valid', placed', old', frame⟩ :=
      one.run framed oneUnique (by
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
    obtain ⟨out, last, calls, held', good, tables, result, _, published, kept⟩ :=
      ih (boot := runtime) (@tail reserved world m) (by rw [List.append_assoc]; exact unique)
        (fun v h => types v (List.mem_cons_of_mem _ h)) distinct
        (by rw [List.append_assoc]; exact apart) typed (extension.trans grown) old' next valid'
        placed' earlier later pending
    rw [List.append_assoc] at tables
    refine ⟨out, last, ⟨m, called, calls⟩, held', good, tables, result, nofun, published, ?_⟩
    intro id block sym inside direct lazy
    have agree := frame.agrees block ⟨inside, by
      intro w hw same
      have := List.mem_singleton.mp hw
      subst w
      exact direct u List.mem_cons_self
        ((Global.ofProgram_symbolsDistinct program.input).injective _ _ _ sym same)⟩
    exact agree.trans (kept id block sym inside
      (fun v hv => direct v (List.mem_cons_of_mem _ hv)) lazy)
  | fill u r ih =>
    simp only [assignments, cells, List.map_cons] at unique types distinct apart slots cold
    obtain ⟨marked, step, tail⟩ := stages
    -- The proof of the initializer also preserves the persistent initial objects.
    have old' : ∀ address, address < start.sourceNext → marked.Persistent (.heap address) := by
      obtain ⟨_, endState, mark, first, last⟩ := step
      have eq : endState = marked := last
      subst endState
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stays⟩ :=
        first extension old held valid ⟨placed, warm.warm⟩ typed
      exact fun a lt => method.preserves mark (stays a lt)
    have oneDistinct := prefixNodup distinct
    obtain ⟨world, m, grown, called, next, valid', placed', warm', frame, typed', _, here⟩ :=
      step.calledAfterWith framed oneDistinct (by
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
    obtain ⟨out, last, calls, held', good, tables, result, empty, published, kept⟩ :=
      ih (boot := runtime) (@tail reserved world m) unique types (by rw [List.append_assoc]; exact distinct)
        (by rw [List.append_assoc]; exact apart) typed' (extension.trans grown)
        old' next valid' placed' warm' later pending
    rw [List.append_assoc] at tables result
    refine ⟨out, last, ⟨m, called, calls⟩, held', good, tables, result, nofun, ?_, ?_⟩
    · intro n found
      cases r with
      | done =>
        have stop : marked = final := @tail reserved world m
        obtain ⟨rfl, rfl⟩ := empty rfl
        cases stop
        have same : u.cell.1 = n := Option.some.inj found
        cases same
        exact here u rfl
      | assign | fill => exact published n found
    intro id block sym inside direct lazy
    obtain ⟨first, second⟩ := lazy u List.mem_cons_self
    exact (preserved sym inside first second).trans (kept id block sym inside direct
      (fun v hv => lazy v (List.mem_cons_of_mem _ hv)))

/-- Sequence direct and lazy calls with a proved memory walk, retaining
the table and the frame outside the declared slots. -/
theorem runStagesUsing {method : CellWalk need} {codes : Name → Value} {boot : Runtime.Interface}
    (framed : ghost.Framed)
    (stages : LaunchUsing method codes strings ghost entry start program runtime ids inits
      members value boot pointers filled order state final reserved allocation memory)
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
    (held : TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry)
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
      CalledWith method program runtime inits value boot order memory last ∧
      TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      (∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1) ∧
      ∀ id block, (Global.ofProgram program.input).findSymbol id = some block → reserved block →
        (∀ u ∈ order.assignments, id ≠ u.pointer.2) →
        (∀ u ∈ order.cells, id ≠ u.cell.2.2.1 ∧ id ≠ u.cell.2.2.2) →
        memory.AgreesAt last block := by
  obtain ⟨w, m, calls, tied, valid, tables, typed, _, _, frame⟩ :=
    runStagesPublished framed stages unique types distinct apart typed extension old held
      valid placed warm slots cold
  exact ⟨w, m, calls, tied, valid, tables, typed, frame⟩

/-- Run an ordered sequence while preserving every reserved global
outside its direct slots and its once slots and flags. -/
theorem runStagesWithFrame {codes : Name → Value} {boot : Runtime.Interface}
    (framed : ghost.Framed)
    (stages : LaunchWith need codes strings ghost entry start program boot runtime ids inits members
      value pointers filled order state final reserved allocation memory)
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
    (held : TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry)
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
      Started program boot runtime inits value order memory last ∧
      TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      (∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1) ∧
      ∀ id block, (Global.ofProgram program.input).findSymbol id = some block → reserved block →
        (∀ u ∈ order.assignments, id ≠ u.pointer.2) →
        (∀ u ∈ order.cells, id ≠ u.cell.2.2.1 ∧ id ≠ u.cell.2.2.2) →
        memory.AgreesAt last block := by
  obtain ⟨world, last, calls, rest⟩ := runStagesUsing framed stages.ordinary unique types
    distinct apart typed extension old held valid placed warm slots cold
  exact ⟨world, last, calls.ordinary, rest⟩

/-- Run the dependency order at a fixed code map, keeping the direct slots
writable and later lazy cells cold until each one's turn. -/
theorem runStagesWith {codes : Name → Value} {boot : Runtime.Interface}
    (framed : ghost.Framed)
    (stages : LaunchWith need codes strings ghost entry start program boot runtime ids inits members
      value pointers filled order state final reserved allocation memory)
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
    (held : TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry)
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
      Started program boot runtime inits value order memory last ∧
      TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      ∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1 := by
  obtain ⟨world, last, calls, tied, good, tables, typed, _⟩ := runStagesWithFrame framed stages
    unique types distinct apart typed extension old held valid placed warm slots cold
  exact ⟨world, last, calls, tied, good, tables, typed⟩

/-- When the first runtime is the ordinary one, the result is a single chain of calls. -/
theorem runStages {codes : Name → Value}
    (framed : ghost.Framed)
    (stages : Launch need codes strings ghost entry start program runtime ids inits members
      value pointers filled order state final reserved allocation memory)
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
    (held : TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry)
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
      TieHeld ids reserved 0 (RouteTie need codes strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      ∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1 := by
  obtain ⟨world, last, called, rest⟩ := runStagesWith (boot := runtime) framed stages unique types
    distinct apart typed extension old held valid placed warm slots cold
  exact ⟨world, last, called.uniform, rest⟩

/-- The first initializer's source execution need only have a matching C call
at the actual initial world. Later calls are uniform in the preceding results. -/
def Begins (need : RouteConfig) (strings : Prop) (ghost : MpzGhost)
    (entry start : BlockAllocation) (program : CheckedProgram) (first runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (decls : List (Decl .impure))
    (inits : List (Name × Clight.Ident)) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident))
    (value : Name → SourceValue) (reserved : Block → Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) (order : InitializerOrder) : Prop :=
  match order with
  | .fill u r =>
      FirstCell need noCode strings ghost entry start program first ids inits members pointers
        filled value reserved allocation state memory u ∧
      r.Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
        program runtime ids decls inits members pointers (filled ++ [u.cell])
  | o => o.Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program runtime ids decls inits members pointers filled

/-- Uniform calls give a valid first call too. The heap relation supplies the
marking rule at every world reachable from the start. -/
theorem Ready.begins (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id =
      some block → block.toNat < start.targetNext.toNat)
    (ready : Ready (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program runtime ids decls inits members pointers filled order) :
    Begins need strings ghost entry start program runtime runtime ids decls inits members
      pointers filled value reserved allocation state memory order := by
  cases order with
  | done | assign => exact ready
  | fill u r =>
    obtain ⟨first, rest⟩ := ready
    refine ⟨?_, rest⟩
    intro last source extension old held valid tables typed
    obtain ⟨i, fn, target, middle, world, traces, named, defined, returns, grown, kept,
        initial, related, resultTyped, stays⟩ :=
      first.run (start := start) source old held valid tables typed
    exact ⟨i, fn, target, middle, world, traces, named, defined, returns, grown, kept,
      initial, related, resultTyped, RouteTie.markReady initial all (extension.trans grown)
        stays globals _, stays⟩

/-- The first-step interface used for decimal globals specializes just the
first call. Every later step sees the extended tables. -/
theorem Begins.launch {boot : Runtime.Interface} (all : need.MarksAll)
    (globals : ∀ id block, (Global.ofProgram program.input).findSymbol id =
      some block → block.toNat < start.targetNext.toNat)
    (runs : InitializersRun value order.units state final)
    (ready : Begins need strings ghost entry start program boot runtime ids decls inits members
      pointers filled value reserved allocation state memory order) :
    LaunchWith need noCode strings ghost entry start program boot runtime ids inits members
      value pointers filled order state final reserved allocation memory := by
  cases order with
  | fill u r =>
    simp only [units] at runs
    obtain ⟨first, rest⟩ := ready
    cases runs with
    | @cons _ _ _ _ marked _ source mark tail =>
      exact ⟨marked, ⟨_, _, mark, first _ source, rfl⟩, rest.stages all globals tail⟩
  | _ => exact Ready.stages (decls := decls) all globals runs ready

/-- Run the first initializer at the initial heap, then run the dependency
order with the enlarged tables. This keeps all earlier static objects live. -/
theorem runFrom {boot : Runtime.Interface}
    (framed : ghost.Framed) (all : need.MarksAll)
    (runs : InitializersRun value order.units state final)
    (ready : Begins need strings ghost entry start program boot runtime ids decls inits members
      pointers filled value reserved allocation state memory order)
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
      Started program boot runtime inits value order memory last ∧
      TieHeld ids reserved 0 (RouteTie need noCode strings ghost.headed entry) world final last ∧
      (∀ block, reserved block → last.validBlock block) ∧
      Closing.TablesWarm members program.input (pointers ++ order.assignments.map CellUnit.pointer)
        (filled ++ order.cells.map (·.cell)) value reserved world last ∧
      ∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1 := by
  exact runStagesWith framed (ready.launch all globals runs) unique types distinct apart typed
    extension old held valid placed warm slots cold

/-- Calls in either order preserve the source objects of the initial world, the heap
relation and both tables. Every later direct slot stays writable and every later once
cell stays cold until its own turn. -/
theorem run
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
      ∀ c ∈ filled ++ order.cells.map (·.cell), GeneratedValueType (value c.1) c.2.1 :=
  runStages framed (ready.stages all globals runs).launch unique types distinct apart typed
    extension old held valid placed warm slots cold

end

end InitializerOrder
end CertiLean.CompCert.V318.Concrete.Runtime
