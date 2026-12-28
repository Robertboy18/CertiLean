/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Access
public import CertiLean.Tactic.Certify.LiveRoot.Graph
public import CertiLean.Tactic.Certify.LiveRoot.Root
public import CertiLean.Tactic.Certify.LiveRoot.Placement
public import CertiLean.Tactic.Certify.Built.Cells
public import CertiLean.Tactic.Certify.Built.Statics

/-!
# Calls with one supplied pointer

The program's statics are read back from the actual file. A pointer can use
its own storage or a checked link through `LiveRoot.back`. Supply any
caller graph with an uncounted root and place its address into that slot.
The reader keeps the same operation contracts and closure hypotheses as
its checked warm proof.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.ToClight

/-- Pointer identity at the LP64 lowering of a recorded name. -/
def entry (key : Name × String) : Name × Clight.Ident :=
  (key.1, LP64ClightContext.sourceIdentifier key.2)

/-- The reader's complete table is covered by one slot and the decoded
statics. Every occurrence of its source name has the same symbol. -/
def covers (pointers : List (Name × Clight.Ident)) (key : Name × String)
    (names : List (Name × String)) : Bool :=
  pointers.contains (entry key) && pointers.all fun x =>
    if x.1 = key.1 then x.2 == (entry key).2 else (names.map entry).contains x

/-- Add the one supplied address to the ordinary static values. -/
def values (statics : GroundStatics) (key : Name × String) (root : SourceAddress) :
    Name → SourceValue :=
  fun name => if name = key.1 then .heap root else .heap (statics.address name)

/-- All pointer globals are kept outside the caller heap. -/
def reserved (p : Clight.ProgramInput) (statics : GroundStatics) (slot : Block) (b : Block) :
    Prop := statics.PointerBlock p b ∨ b = slot

variable {input : Closing.Input} {codes : Name → Value} {plan : StaticPlan}
  {key : Name × String} {names : List (Name × String)}
  {pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
  {orig linked : Memory.State} {slot : Block} {first : BlockAllocation}

/-- Move the held static heap across the in-place link. The unresolved
pointer cannot alias a static object's count word or a static pointer. -/
theorem linkedHeap
    (init : Global.initialMemory input.program.input = some orig)
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items
      codes plan first orig)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (link : Backed input.program.input (entry key).2 slot orig linked) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    let keep := reserved input.program.input statics slot
    statics.Placed input.program.input (statics.PointerBlock input.program.input) first linked ∧
      (∀ b, statics.PointerBlock input.program.input b → b ≠ slot) ∧
      ∀ digits, HeapHeld .all codes True keep (first.withDigits digits) plan.state linked := by
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  obtain ⟨placed, outside⟩ := input.staticWorld_placed init world reads
  have separate : ∀ b, statics.PointerBlock input.program.input b → b ≠ slot := by
    rintro b ⟨x, member, sym⟩ rfl
    obtain ⟨_, symbol, _, _, load⟩ := placed x member
    cases sym.symm.trans symbol
    rw [link.noWord] at load
    contradiction
  refine ⟨?_, separate, fun digits => ?_⟩
  · intro x member
    obtain ⟨b, sym, inside, below, load⟩ := placed x member
    exact ⟨b, sym, inside, below,
      ((link.agrees b (outside _ inside).1 (separate _ inside)).load _ _).symm.trans load⟩
  · refine frame (m := orig) ?_ link.frontier
      (fun b valid away => link.agrees b valid (fun eq => away (.inr eq)))
    refine TieHeld.heapHeld (projectionIds := dispatcherIds)
      ⟨world.relation ?_, world.countsReady 0, world.routeTie .all True digits.ghost⟩ ?_
    · rintro a below (inside | same)
      · exact (outside _ inside).2 a below rfl
      · have load := world.counts a below
        rw [same, link.noCount] at load
        contradiction
    · rintro b (inside | rfl)
      · exact (outside b inside).1
      · exact link.valid

/-- The installed slot and ordinary globals jointly realize every read
of the original body table. -/
theorem placedAt {root : SourceAddress} {s : CertiLean.Runtime.State} {w : BlockAllocation}
    {before after : Memory.State}
    (symbol : (Global.ofProgram input.program.input).findSymbol (entry key).2 = some slot)
    (table : covers pointers key names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (ordinary : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      statics.Placed input.program.input (statics.PointerBlock input.program.input) first linked)
    (separate : ∀ b, (plan.statics input.programCertificate.surfaceUnit.items names).PointerBlock
      input.program.input b → b ≠ slot)
    (held : HeapHeld .all codes True (reserved input.program.input
      (plan.statics input.programCertificate.surfaceUnit.items names) slot) w s after)
    (found : s.Persistent (.heap root)) (extension : first.Extends w)
    (kept : Memory.State.PreservesReservedBlocks (reserved input.program.input
      (plan.statics input.programCertificate.surfaceUnit.items names) slot) linked before)
    (store : before.store .int64 slot 0 (.pointer (w.embedding root) Offset.zero) = some after)
    (load : after.load .int64 slot 0 = some (.pointer (w.embedding root) Offset.zero)) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    Closing.TablesWarm members input.program.input pointers [] (values statics key root)
      (reserved input.program.input statics slot) w after := by
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  have full : (StaticValues.mk pointers (values statics key root)).Placed input.program.input
      (reserved input.program.input statics slot) w after := by
    intro x member
    simp only [covers, Bool.and_eq_true, List.all_eq_true] at table
    have here := table.2 x member
    split at here
    · rename_i same
      obtain ⟨_, address, _⟩ := found _ rfl
      simp only [values, same, ↓reduceIte]
      exact ⟨slot, _, (beq_iff_eq.mp here).symm ▸ symbol, .inr rfl, trivial, load,
        held.pointer address⟩
    · rename_i different
      obtain ⟨b, word, symbol, inside, obj, read, rel⟩ :=
        (GroundStatics.placed_iff.mp ordinary) x (List.contains_iff_mem.mp here)
      have agrees := (kept.agrees b (.inl inside)).trans
        (Memory.State.store_agreesAt_of_ne (separate _ inside) store)
      simp only [values, different, ↓reduceIte]
      exact ⟨b, word, symbol, .inl inside, obj, (agrees.load _ _).symm.trans read,
        rel.transport extension⟩
  exact ⟨fun member h => full.placedAt (Closing.Input.of_tableObjectsCheck objects member h), nofun⟩

/-- The installed slot and ordinary globals jointly realize every read
of the original body table. -/
theorem placed {root : SourceAddress} {s : CertiLean.Runtime.State} {w : BlockAllocation}
    {before after : Memory.State}
    (link : Backed input.program.input (entry key).2 slot orig linked)
    (table : covers pointers key names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (ordinary : let statics := plan.statics input.programCertificate.surfaceUnit.items names
      statics.Placed input.program.input (statics.PointerBlock input.program.input) first linked)
    (separate : ∀ b, (plan.statics input.programCertificate.surfaceUnit.items names).PointerBlock
      input.program.input b → b ≠ slot)
    (held : HeapHeld .all codes True (reserved input.program.input
      (plan.statics input.programCertificate.surfaceUnit.items names) slot) w s after)
    (found : s.Persistent (.heap root)) (extension : first.Extends w)
    (kept : Memory.State.PreservesReservedBlocks (reserved input.program.input
      (plan.statics input.programCertificate.surfaceUnit.items names) slot) linked before)
    (store : before.store .int64 slot 0 (.pointer (w.embedding root) Offset.zero) = some after)
    (load : after.load .int64 slot 0 = some (.pointer (w.embedding root) Offset.zero)) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    Closing.TablesWarm members input.program.input pointers [] (values statics key root)
      (reserved input.program.input statics slot) w after :=
  placedAt link.symbol table objects ordinary separate held found extension kept store load

/-- The concrete global store, followed by the exact reader continuation. -/
def Installed (codes : Name → Value) (p : Clight.ProgramInput) (statics : GroundStatics)
    (key : Name × String) (first : BlockAllocation) (slot : Block) (linked : Memory.State)
    (after : AfterCells) (digits : DigitTable) (s : CertiLean.Runtime.State)
    (root : SourceAddress) : Prop :=
  let keep := reserved p statics slot
  ∃ w before installed, first.Extends w ∧ w.digits = digits ∧
    Memory.State.PreservesReservedBlocks keep linked before ∧
    before.store .int64 slot 0 (.pointer (w.embedding root) Offset.zero) = some installed ∧
    installed.load .int64 slot 0 = some (.pointer (w.embedding root) Offset.zero) ∧
    HeapHeld .all codes True keep w s installed ∧
    after (values statics key root) keep w s installed

/-- A locally defined slot must also be separate from the statics.
For an external declaration separation follows from the absent word. -/
noncomputable def Origin.checked (origin : Origin) (input : Closing.Input) (key : Name × String)
    (names : List (Name × String)) : Bool :=
  match origin with
  | .imported => origin.check input key
  | .defined => origin.check input key && (names.map entry).all (·.2 != (entry key).2)

/-- Hold the static heap with the chosen slot reserved. The actual
initial memory supplies every block in the same-file case. -/
theorem Origin.ready {origin : Origin}
    (init : Global.initialMemory input.program.input = some orig)
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items
      codes plan first orig)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (check : origin.checked input key names = true) :
    let statics := plan.statics input.programCertificate.surfaceUnit.items names
    ∃ slot linked, origin.Storage input key slot orig linked ∧
      statics.Placed input.program.input (statics.PointerBlock input.program.input) first linked ∧
      (∀ b, statics.PointerBlock input.program.input b → b ≠ slot) ∧
      ∀ digits, HeapHeld .all codes True (reserved input.program.input statics slot)
        (first.withDigits digits) plan.state linked := by
  let statics := plan.statics input.programCertificate.surfaceUnit.items names
  cases origin
  · obtain ⟨slot, linked, link⟩ := back input.programCertificate.definitionNamesNodup
      (id := (entry key).2) check init
    exact ⟨slot, linked, link, linkedHeap init world reads (key := key) link⟩
  · simp only [Origin.checked, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at check
    obtain ⟨placed, outside⟩ := input.staticWorld_placed init world reads
    have start : plan.Start input.program.input input.programCertificate.surfaceUnit.items codes
        (statics.PointerBlock input.program.input) first plan.state orig :=
      ⟨init, world, outside, rfl⟩
    obtain ⟨slot, linked, storage, full⟩ := Origin.reserve check.1 start
    have same : linked = orig := storage.2.2
    subst linked
    refine ⟨slot, orig, storage, placed, ?_, fun digits => ?_⟩
    · rintro b ⟨x, member, sym⟩ rfl
      exact check.2 x member ((Global.ofProgram_symbolsDistinct input.program.input).injective
        _ _ _ sym storage.symbol)
    · refine TieHeld.heapHeld (projectionIds := dispatcherIds)
        ⟨world.relation ?_, world.countsReady 0, world.routeTie .all True digits.ghost⟩ ?_
      · exact fun a below inside => (full.2.2.1 _ inside).2 a below rfl
      · exact fun b inside => (full.2.2.1 b inside).1

/-- The initial statics and one writable slot. A caller can provide any
persistent root in its graph or simply the child of a fresh reference. The
second case constructs the reference itself. The flag checks for reference
operations in the reader. This claim does not run a module initializer. -/
def Origin.Runs (origin : Origin) (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool) (after : AfterCells) : Prop :=
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  covers pointers key names = true ∧
  origin.checked input key names = true ∧
  directAccess (members.map Closing.Input.declaration) = access ∧
  ∃ orig first slot linked,
    Global.initialMemory input.program.input = some orig ∧
    StaticWorld input.program.input items codes plan first orig ∧
    origin.Storage input key slot orig linked ∧
    statics.Placed input.program.input (statics.PointerBlock input.program.input) first linked ∧
    ∀ digits : DigitTable, ∀ s, Graph codes plan.state s →
      let holds := Installed codes input.program.input statics key first slot linked after digits
      (∀ root, s.Persistent (.heap root) → holds s root) ∧
      (∀ v, GraphValue s v →
        let obj := Source.Model.CellKind.ref.object v
        holds ((s.allocate obj).1.replaceObject s.next (obj.withReferences .uncounted)) s.next)

/-- The initial statics and an actual linked slot. A caller can provide any
persistent root in its graph or simply the child of a fresh reference. The
second case constructs the reference itself. The flag checks for reference
operations in the reader. This claim does not run a module initializer. -/
def Runs (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident)) (access : Bool) (after : AfterCells) : Prop :=
  Origin.imported.Runs codes input plan names key members pointers access after

/-- Place a caller graph at the initial statics, carrying an additional
checked heap invariant through the store to the global. -/
theorem Origin.runWith (place : Placement .all) {origin : Origin} {access : Bool} {need : RouteNeeds} {after : AfterCells}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (table : covers pointers key names = true)
    (decl : origin.checked input key names = true)
    (checked : directAccess (members.map Closing.Input.declaration) = access)
    (safe : place.check plan.replayState = true)
    (reader : (place.atCodes need codes input.program members pointers []).Implies after) :
    origin.Runs codes input plan names key members pointers access after := by
  rw [StaticPlan.replayState_eq] at safe
  obtain ⟨orig, init, first, worlds⟩ := input.staticWorld sound
  have world := worlds codes coded
  obtain ⟨slot, linked, link, ordinary, separate, base⟩ := Origin.ready init world reads decl
  refine ⟨table, decl, checked, orig, first, slot, linked, init, world, link, ordinary, ?_⟩
  intro digits
  have useRoot : ∀ s, Graph codes plan.state s → ∀ root, s.Persistent (.heap root) →
      Installed codes input.program.input (plan.statics input.programCertificate.surfaceUnit.items names)
        key first slot linked after digits s root := by
    intro s graph root found
    obtain ⟨w, before, ext, same, kept, held, extra⟩ := place.realize safe (base digits) graph
    have writable := ((kept.agrees slot (.inr rfl)).validAccess _ _ _).symm.trans link.writable
    obtain ⟨installed, store, load, ready⟩ := install held (.inr rfl) writable found
    refine ⟨w, before, installed, ext, same, kept, store, load, ready,
      reader ⟨?_, place.store extra held (.inr rfl) store⟩⟩
    exact ⟨nofun, ready.of_all,
      placedAt link.symbol table objects ordinary separate ready found ext kept store load⟩
  intro s graph
  refine ⟨useRoot s graph, fun _ child => ?_⟩
  obtain ⟨more, root⟩ := graph.uncountedRef child
  exact useRoot _ more _ root

/-- Discharge the memory and placement premises of a checked reader, leaving
the original source-call obligations of its graph theorem unchanged. -/
theorem Origin.run {origin : Origin} {access : Bool} {need : RouteNeeds} {after : AfterCells}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (table : covers pointers key names = true)
    (decl : origin.checked input key names = true)
    (checked : directAccess (members.map Closing.Input.declaration) = access)
    (reader : (AfterCells.atCodes need codes input.program members pointers []).Implies after) :
    origin.Runs codes input plan names key members pointers access after :=
  Origin.runWith .basic sound coded reads objects table decl checked rfl
    (Placement.basicReader reader)

/-- Discharge the memory and placement premises of a checked reader, leaving
the original source-call obligations of its graph theorem unchanged. -/
theorem run {access : Bool} {need : RouteNeeds} {after : AfterCells}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (table : covers pointers key names = true)
    (decl : declarationCheck input.program.input (entry key).2 = true)
    (checked : directAccess (members.map Closing.Input.declaration) = access)
    (reader : (AfterCells.atCodes need codes input.program members pointers []).Implies after) :
    Runs codes input plan names key members pointers access after :=
  Origin.run (origin := .imported) sound coded reads objects table decl checked reader

end CertiLean.EndToEnd.LiveRoot
