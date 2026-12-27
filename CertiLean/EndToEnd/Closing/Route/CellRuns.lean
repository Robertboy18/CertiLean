/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Helpers
public import CertiLean.EndToEnd.Closing.Route.Cells

/-!
# The source runs of the initializers of a list of once cells

The value of a once cell is known only after its initializer has run: an object is the address that
the run allocates. The claims about filled cells therefore take the source runs of the initializers as
their hypothesis (`InitializersRun`). This file gives such runs, so it shows that the hypothesis can
be met.

* `RootsReady base pointers filled value state`: the facts on the source state that go along the
  list. Every counted object is a constructor at an address of at least `base` (`Pack.Graph`), and
  the statics and the filled cells hold persistent values of their types.
* `WordsKnown words value`: the values of some cells are known tagged words, as those of
  `_closed_0 := Int.ofNat 1` and `_closed_1 := Int.neg _closed_0`. A later initializer computes with
  them.
* `CellSource P base pointers filled words cell code word?`: from every such state, where the words
  `words` are known, the body `code` of the initializer of `cell` returns a value of the type of the
  cell, the tagged word `word?` when there is one, and keeps these facts.
  `CellSource.of_initializerRun` gives it from one evaluation of the body (`initializerRun?`) when
  the value is an object, `CellSource.of_persistent` from runs that return a persistent value.
* `CellsSource`: every initializer of a list has its source runs after the cells before it.
* `CellsSource.exists_run`: then there are values and a last state with `InitializersRun`, for every
  list and every module.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Ownership.Invariant

/-- **The statics and the filled cells can be read at the source state `state`**: every counted
object is a constructor at an address of at least `base` with present fields (`graph`), every
static of `pointers` has a persistent value that is an object of `state` or a tagged word
(`statics`), and every cell of `filled` has a persistent value of its type (`cells`). -/
structure RootsReady (base : Nat) (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (state : CertiLean.Runtime.State) : Prop where
  graph : Closing.Pack.Graph base state
  statics : ∀ static ∈ pointers,
    state.Persistent (value static.1) ∧ PresentValue state (value static.1)
  cells : ∀ cell ∈ filled,
    GeneratedValueType (value cell.1) cell.2.1 ∧ state.Persistent (value cell.1)

/-- `RootsReady` passes to a part of the statics and of the filled cells. -/
theorem RootsReady.subset {base : Nat} {pointers fewerPointers : List (Name × Clight.Ident)}
    {filled fewer : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {state : CertiLean.Runtime.State} (roots : RootsReady base pointers filled value state)
    (inPointers : fewerPointers ⊆ pointers) (inFilled : fewer ⊆ filled) :
    RootsReady base fewerPointers fewer value state :=
  ⟨roots.graph, fun static member => roots.statics static (inPointers member),
    fun cell member => roots.cells cell (inFilled member)⟩

/-- A present value that is persistent in a later state is present there. -/
theorem _root_.CertiLean.Source.Ownership.Invariant.PresentValue.of_persistent
    {state later : CertiLean.Runtime.State} {value : SourceValue}
    (present : PresentValue state value) (persistent : later.Persistent value) :
    PresentValue later value := by
  cases value with
  | tagged => trivial
  | heap address =>
      obtain ⟨_, lookup, -⟩ := persistent address rfl
      exact Option.isSome_iff_exists.mpr ⟨_, lookup⟩
  | scalar => exact present

/-- After the step of the cold read of a value, the value is persistent. -/
theorem _root_.CertiLean.Runtime.MarkCell.persistent {value : SourceValue}
    {state later : CertiLean.Runtime.State} (mark : CertiLean.Runtime.MarkCell value state later) :
    later.Persistent value := by
  cases value with
  | scalar => exact fun _ same => nomatch same
  | tagged | heap => exact CertiLean.Runtime.MarkPersistent.persistent mark

/-- The step of the cold read keeps a graph of constructors. -/
theorem _root_.CertiLean.Runtime.MarkCell.graph {base : Nat} {value : SourceValue}
    {state later : CertiLean.Runtime.State} (mark : CertiLean.Runtime.MarkCell value state later)
    (graph : Closing.Pack.Graph base state) : Closing.Pack.Graph base later := by
  cases value with
  | scalar =>
      obtain rfl : later = state := mark
      exact graph
  | tagged | heap => exact graph.mark mark

/-- Each entry of `words` is the tagged word that is the value of its name. -/
def WordsKnown (words : List (Name × Nat)) (value : Name → SourceValue) : Prop :=
  ∀ entry ∈ words, value entry.1 = .tagged entry.2

/-- The values `value` with the tagged words of `words` at their names. -/
def valuesWithWords (words : List (Name × Nat)) (value : Name → SourceValue) (name : Name) :
    SourceValue :=
  match words.lookup name with
  | some word => .tagged word
  | none => value name

/-- Known words change no value. -/
theorem WordsKnown.valuesWithWords_eq {words : List (Name × Nat)} {value : Name → SourceValue}
    (known : WordsKnown words value) : valuesWithWords words value = value := by
  funext name
  unfold valuesWithWords
  split
  · rename_i word found
    exact (known (name, word) (mem_of_lookup found)).symm
  · rfl

/-- The known words after the initializer of the cell `name`: also `word?` when there is one. -/
def recordWord (name : Name) (word? : Option Nat) (words : List (Name × Nat)) :
    List (Name × Nat) :=
  match word? with
  | some word => (name, word) :: words
  | none => words

/-- **The source runs of the initializer of a cell**, after the cells `filled`. From every state
where the statics and the filled cells can be read (`RootsReady`) and the values of the cells in
`words` are these tagged words (`WordsKnown`), the body `code`, in the calls of the module `P` with
their values, returns a value of the type of `cell`, which is the tagged word `word?` when there is
one. After the return the counted objects are again constructors from `base` on, every uncounted
object is still uncounted, and the source step of the cold read (`Runtime.MarkCell`) has a run. The
run has no call of the tables of standard externs. -/
def CellSource (P : List (Decl .impure)) (base : Nat) (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (words : List (Name × Nat))
    (cell : Name × Expr × Clight.Ident × Clight.Ident) (code : Code .impure) (word? : Option Nat) :
    Prop :=
  ∀ ⦃value state⦄, RootsReady base pointers filled value state → WordsKnown words value →
    ∃ result last marked,
      Exec (Closing.Pack.machine P (Closing.tablesStored pointers filled value)) .empty
          (Source.Model.enter state) code (.returned result last) ∧
        GeneratedValueType result cell.2.1 ∧
          Closing.Pack.Graph base (Source.Model.leave state last) ∧
            state.KeepsUncounted (Source.Model.leave state last) ∧
              CertiLean.Runtime.MarkCell result (Source.Model.leave state last) marked ∧
                ∀ word ∈ word?, result = .tagged word

/-- **Every initializer of a list has its source runs after the cells before it** (`CellSource`),
when the cells `filled` come before the list and the words `words` of some of them are known. The
module of each reads statics of `pointers` and cells that come before its own, and a `cases` of it
reads every tag (`CellUnit.smallTags`), as in the runs of `CellSource`. Its word is known to the later
ones when it returns a fixed one. -/
def CellsSource (base : Nat) (pointers : List (Name × Clight.Ident)) :
    List (Name × Expr × Clight.Ident × Clight.Ident) → List (Name × Nat) → List CellUnit → Prop
  | _, _, [] => True
  | filled, words, unit :: later => ∃ word? : Option Nat,
      ((unit.smallTags = false ∧ unit.pointers ⊆ pointers ∧ unit.cells ⊆ filled) ∧
          CellSource unit.calls base unit.pointers unit.cells words unit.cell unit.code word?) ∧
        CellsSource base pointers (filled ++ [unit.cell]) (recordWord unit.cell.1 word? words) later

/-- One more initializer in front of a list that has its source runs (`CellsSource`): the initializer
of `unit`, whose module reads parts of the tables (`within`) and whose `cases` reads every tag
(`plain`), runs after the cells `filled` (`source`), and the later ones run after it, knowing its word
`word?` when there is one (`rest`). -/
theorem CellsSource.cons {base : Nat} {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {words : List (Name × Nat)}
    {unit : CellUnit} {later : List CellUnit} (word? : Option Nat) (plain : unit.smallTags = false)
    (within : unit.pointers ⊆ pointers ∧ unit.cells ⊆ filled)
    (source : CellSource unit.calls base unit.pointers unit.cells words unit.cell unit.code word?)
    (rest : CellsSource base pointers (filled ++ [unit.cell])
      (recordWord unit.cell.1 word? words) later) :
    CellsSource base pointers filled words (unit :: later) :=
  ⟨word?, ⟨⟨plain, within⟩, source⟩, rest⟩

/-- The stored values of the two tables depend on the values only at the names of their entries. -/
theorem _root_.CertiLean.EndToEnd.Closing.tablesStored_congr
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value other : Name → SourceValue}
    (statics : ∀ static ∈ pointers, other static.1 = value static.1)
    (filled : ∀ cell ∈ cells, other cell.1 = value cell.1) :
    Closing.tablesStored pointers cells other = Closing.tablesStored pointers cells value := by
  funext name
  unfold Closing.tablesStored StaticValues.storedWithCells
  congr 1
  · unfold StaticValues.stored
    split
    · rename_i found
      obtain ⟨static, member, same⟩ := List.any_eq_true.mp found
      rw [← eq_of_beq same]
      exact congrArg some (statics static member)
    · rfl
  · unfold OnceStatics.stored
    split
    · rename_i found
      obtain ⟨listed, member, same⟩ := List.any_eq_true.mp found
      obtain ⟨cell, inside, rfl⟩ := List.mem_map.mp member
      rw [← eq_of_beq same]
      exact congrArg some (filled cell inside)
    · rfl

/-- A returning run with the calls of the module `P` is one over primitives with more calls. -/
private theorem returned_mono {primitives : CertiLean.Runtime.Primitives}
    {call : Name → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State →
      SourceValue → Prop}
    (le : ∀ name arguments state later result, primitives.call name arguments state later result →
      call name arguments state later result)
    {P : List (Decl .impure)} {state last : CertiLean.Runtime.State} {code : Code .impure}
    {result : SourceValue}
    (execution : Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty state code
      (.returned result last)) :
    Exec (CertiLean.Runtime.model
      (({ primitives with call } : CertiLean.Runtime.Primitives).closeCalls P)) .empty state code
        (.returned result last) :=
  Source.exec_mono (rt := CertiLean.Runtime.model (primitives.closeCalls P))
    (c := (({ primitives with call } : CertiLean.Runtime.Primitives).closeCalls P).call)
    (fun _ _ _ _ _ called => Source.closedCall_mono
      (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) call le
        called)
    execution

/-- **The initializers of a list of once cells run in the source.** Let every initializer of `units`
have its source runs after the cells before it (`CellsSource`), let the names of the cells be distinct
from each other and from those of the statics, let the statics and the filled cells be readable at
`state` (`RootsReady`), and let the known words be those of filled cells (`known`, `listed`). Then
there are values, the given ones at the statics and at the filled cells, with which the initializers
run one after another (`InitializersRun`), and at the last state the statics and all cells are
readable, so every cell has a persistent value of its type. -/
theorem CellsSource.exists_run {base : Nat} {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {words : List (Name × Nat)}
    {units : List CellUnit} (sources : CellsSource base pointers filled words units)
    (apart : ∀ static ∈ pointers, ∀ unit ∈ units, static.1 ≠ unit.cell.1)
    (distinct : ((filled ++ units.map (·.cell)).map (·.1)).Nodup) {value : Name → SourceValue}
    {state : CertiLean.Runtime.State} (roots : RootsReady base pointers filled value state)
    (known : WordsKnown words value) (listed : ∀ entry ∈ words, ∃ cell ∈ filled, cell.1 = entry.1) :
    ∃ values final, (∀ static ∈ pointers, values static.1 = value static.1) ∧
      (∀ cell ∈ filled, values cell.1 = value cell.1) ∧
        InitializersRun values units state final ∧
          RootsReady base pointers (filled ++ units.map (·.cell)) values final := by
  induction units generalizing filled words value state with
  | nil =>
      exact ⟨value, state, fun _ _ => rfl, fun _ _ => rfl, .nil, by
        rw [List.map_nil, List.append_nil]
        exact roots⟩
  | cons unit later ih =>
      obtain ⟨word?, ⟨⟨plain, inPointers, inFilled⟩, source⟩, rest⟩ := sources
      obtain ⟨result, last, marked, execution, typed, graph, keeps, mark, isWord⟩ :=
        source (roots.subset inPointers inFilled) known
      have fresh : ∀ earlier ∈ filled, earlier.1 ≠ unit.cell.1 := by
        rw [List.map_cons, List.map_append, List.map_cons, List.nodup_append] at distinct
        exact fun earlier member =>
          distinct.2.2 _ (List.mem_map_of_mem member) _ List.mem_cons_self
      have differs := fun static member => apart static member unit List.mem_cons_self
      -- The map of the values with the new cell, and the roots after its marks.
      obtain ⟨next, atCell, elsewhere⟩ : ∃ next : Name → SourceValue, next unit.cell.1 = result ∧
          ∀ name, name ≠ unit.cell.1 → next name = value name :=
        ⟨fun name => if name = unit.cell.1 then result else value name, ite_eq_left rfl,
          fun _ other => ite_eq_right other⟩
      have stays : ∀ {other : SourceValue}, state.Persistent other → marked.Persistent other :=
        fun persistent => mark.preserves_persistent (persistent.of_keeps keeps)
      obtain ⟨values, final, staticValues, filledValues, runs, finalRoots⟩ :=
        ih rest (fun static member other inside =>
            apart static member other (List.mem_cons_of_mem _ inside))
          (by rw [List.append_assoc]; exact distinct) (value := next) (state := marked)
          { graph := mark.graph graph
            statics := fun static member => by
              rw [elsewhere _ (differs static member)]
              have ⟨persistent, present⟩ := roots.statics static member
              exact ⟨stays persistent, present.of_persistent (stays persistent)⟩
            cells := fun other member => by
              rcases List.mem_append.mp member with member | member
              · rw [elsewhere _ (fresh other member)]
                exact ⟨(roots.cells other member).1, stays (roots.cells other member).2⟩
              · obtain rfl := List.mem_singleton.mp member
                rw [atCell]
                exact ⟨typed, mark.persistent⟩ }
          (by
            have earlier : ∀ entry ∈ words, next entry.1 = .tagged entry.2 := fun entry member => by
              obtain ⟨cell, inside, same⟩ := listed entry member
              rw [elsewhere _ (same ▸ fresh cell inside)]
              exact known entry member
            intro entry member
            unfold recordWord at member
            split at member
            · rename_i word
              rcases List.mem_cons.mp member with rfl | member
              · exact atCell.trans (isWord word rfl)
              · exact earlier entry member
            · exact earlier entry member)
          (by
            have earlier : ∀ entry ∈ words, ∃ cell ∈ filled ++ [unit.cell], cell.1 = entry.1 :=
              fun entry member =>
                let ⟨cell, inside, same⟩ := listed entry member
                ⟨cell, List.mem_append_left _ inside, same⟩
            intro entry member
            unfold recordWord at member
            split at member
            · rcases List.mem_cons.mp member with rfl | member
              · exact ⟨unit.cell, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
              · exact earlier entry member
            · exact earlier entry member)
      have sameStatics : ∀ static ∈ pointers, values static.1 = value static.1 :=
        fun static member =>
          (staticValues static member).trans (elsewhere _ (differs static member))
      have sameFilled : ∀ earlier ∈ filled, values earlier.1 = value earlier.1 :=
        fun earlier member => (filledValues earlier (List.mem_append_left _ member)).trans
          (elsewhere _ (fresh earlier member))
      have sameCell : values unit.cell.1 = result :=
        (filledValues unit.cell (List.mem_append_right _ List.mem_cons_self)).trans atCell
      have sameTables : Closing.tablesStored unit.pointers unit.cells values =
          Closing.tablesStored unit.pointers unit.cells value :=
        Closing.tablesStored_congr (fun static member => sameStatics static (inPointers member))
          fun earlier member => sameFilled earlier (inFilled member)
      -- The run is one in the model with the calls of the tables too, when the module has them.
      have widened := returned_mono
        (call := ((Source.Model.routePrims unit.externs false).withWarmCells
          (Closing.tablesStored unit.pointers unit.cells value)).call)
        (fun _ _ _ _ _ => CertiLean.Runtime.Primitives.withWarmCells_mono _
          (CertiLean.Runtime.Primitives.withTablesIf_of_call unit.externs)) execution
      exact ⟨values, final, sameStatics, sameFilled,
        .cons (by rw [sameCell, sameTables, plain]; exact widened) (sameCell ▸ mark) runs,
        by rw [List.append_assoc] at finalRoots; exact finalRoots⟩

/-- The evaluation of a body succeeds, with the tagged word `word?` when there is one. -/
def returnsWord? (word? : Option Nat) (out : Option (CertiLean.Runtime.State × SourceValue)) :
    Bool :=
  match word?, out with
  | none, some _ => true
  | some word, some (_, .tagged result) => result == word
  | _, _ => false

/-- **An initializer whose body evaluates to an object has its source runs** (`CellSource`), for
every program. Let the evaluation `Pack.valueWith?` of the body succeed from every state and for
every map of values with the known words (`checked`), with a handler `call value` that is sound for
the calls of the module (`sound`), over roots `names` that are statics or filled cells of an object
type (`listed`), and let the type of the cell be an object type. -/
theorem CellSource.of_valueWith {P : List (Decl .impure)} {base : Nat}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {words : List (Name × Nat)}
    {cell : Name × Expr × Clight.Ident × Clight.Ident} {code : Code .impure} {word? : Option Nat}
    {scalars : Bool} {call : (Name → SourceValue) → Closing.Pack.Handler} {names : List Name}
    (sound : ∀ value, Closing.Pack.SoundWith scalars P (Closing.tablesStored pointers filled value)
      names value (call value))
    (listed : ∀ name ∈ names, (∃ static ∈ pointers, static.1 = name) ∨
      ∃ earlier ∈ filled, earlier.1 = name ∧ Direct.isObjectType earlier.2.1 = true)
    (object : Direct.isObjectType cell.2.1 = true)
    (checked : ∀ value state, returnsWord? word?
      (Closing.Pack.valueWith? scalars (call (valuesWithWords words value)) P
        (Closing.tablesStored pointers filled (valuesWithWords words value)) names
        (valuesWithWords words value) (Source.Model.enter state) code) = true) :
    CellSource P base pointers filled words cell code word? := by
  intro value state roots known
  have found := checked value state
  rw [known.valuesWithWords_eq] at found
  obtain ⟨last, result, ran, isWord⟩ : ∃ last result,
      Closing.Pack.valueWith? scalars (call value) P (Closing.tablesStored pointers filled value)
        names value (Source.Model.enter state) code = some (last, result) ∧
      ∀ word ∈ word?, result = .tagged word := by
    unfold returnsWord? at found
    split at found
    · rename_i out ran
      exact ⟨out.1, out.2, ran, nofun⟩
    · rename_i word last result ran
      refine ⟨last, _, ran, fun other same => ?_⟩
      cases same
      rw [eq_of_beq found]
    · exact Bool.noConfusion found
  obtain ⟨marked, execution, graph, present, mark, kept⟩ :=
    Closing.Pack.buildValueWith (sound value)
      (fun name member => by
        rcases listed name member with ⟨static, inside, rfl⟩ | ⟨earlier, inside, rfl, -⟩
        · exact StaticValues.storedWithCells_of_static inside
        · exact StaticValues.storedWithCells_of_cell (List.mem_map_of_mem inside))
      (fun name member => by
        rcases listed name member with ⟨static, inside, rfl⟩ | ⟨earlier, inside, rfl, isObject⟩
        · exact roots.statics static inside
        · obtain ⟨typed, persistent⟩ := roots.cells earlier inside
          refine ⟨persistent, ?_⟩
          have := typed.isObject_of_isObjectType isObject
          cases same : value earlier.1 with
          | tagged => trivial
          | heap address =>
              obtain ⟨_, lookup, -⟩ := persistent address same
              exact Option.isSome_iff_exists.mpr ⟨_, lookup⟩
          | scalar => rw [same] at this; exact this)
      roots.graph ran
  have emission := Direct.ofImpureType_of_isObjectType _ object
  have keeps : state.KeepsUncounted (Source.Model.leave state last) :=
    fun other found lookup uncounted => ⟨found, kept other found lookup, uncounted⟩
  cases result with
  | tagged word =>
      exact ⟨_, last, marked, execution, .tagged word _ emission, graph, keeps, mark, isWord⟩
  | heap address =>
      exact ⟨_, last, marked, execution, .heap address _ emission, graph, keeps, mark, isWord⟩
  | scalar => exact present.elim

/-- The names of the closed terms with an object: the statics `pointers` and the cells of `filled`
with an object type. -/
def objectRoots (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) : List Name :=
  pointers.map (·.1) ++ (filled.filter fun cell => Direct.isObjectType cell.2.1).map (·.1)

/-- The evaluation of the body `code` of an initializer from the source state `state`
(`Pack.valueWith?`): reads of the statics and cells `objectRoots pointers filled` give their values
`value`, a call of a declaration of `P` evaluates its body, with at most `fuel` calls inside each
other, and another call is one of a modeled extern on tagged words (`Pack.invokeWith`). -/
def initializerRun? (P : List (Decl .impure)) (pointers : List (Name × Clight.Ident))
    (filled : List (Name × Expr × Clight.Ident × Clight.Ident)) (fuel : Nat) (code : Code .impure)
    (value : Name → SourceValue) (state : CertiLean.Runtime.State) :
    Option (CertiLean.Runtime.State × SourceValue) :=
  let stored := Closing.tablesStored pointers filled value
  let names := objectRoots pointers filled
  Closing.Pack.valueWith? true (Closing.Pack.invokeWith true P stored names value fuel) P stored
    names value (Source.Model.enter state) code

/-- **An initializer whose body evaluates to an object has its source runs**:
`CellSource.of_valueWith` at the evaluation `initializerRun?`. For every module, table and body. -/
theorem CellSource.of_initializerRun {P : List (Decl .impure)} {base : Nat}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {words : List (Name × Nat)}
    {cell : Name × Expr × Clight.Ident × Clight.Ident} {code : Code .impure} {word? : Option Nat}
    (fuel : Nat) (object : Direct.isObjectType cell.2.1 = true)
    (checked : ∀ value state, returnsWord? word?
      (initializerRun? P pointers filled fuel code (valuesWithWords words value) state) = true) :
    CellSource P base pointers filled words cell code word? := by
  have listed : ∀ name ∈ objectRoots pointers filled, (∃ static ∈ pointers, static.1 = name) ∨
      ∃ earlier ∈ filled, earlier.1 = name ∧ Direct.isObjectType earlier.2.1 = true := by
    intro name member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨static, inside, same⟩ := List.mem_map.mp member
      exact .inl ⟨static, inside, same⟩
    · obtain ⟨earlier, inside, same⟩ := List.mem_map.mp member
      obtain ⟨inside, object⟩ := List.mem_filter.mp inside
      exact .inr ⟨earlier, inside, same, object⟩
  exact .of_valueWith (scalars := true) (names := objectRoots pointers filled)
    (call := fun value => Closing.Pack.invokeWith true P
      (Closing.tablesStored pointers filled value) (objectRoots pointers filled) value fuel)
    (fun value => Closing.Pack.invokeWith_sound (fun name member => by
      rcases listed name member with ⟨static, inside, rfl⟩ | ⟨earlier, inside, rfl, -⟩
      · exact StaticValues.storedWithCells_of_static inside
      · exact StaticValues.storedWithCells_of_cell (List.mem_map_of_mem inside)) fuel)
    listed object checked

/-- **An initializer that returns a persistent value has its source runs** (`CellSource`): from
every state where the roots can be read, its body returns a value of the type of the cell that is
persistent already, and leaves the state as it was. So the marks of the cold read change nothing.
A fixed scalar or tagged word is such a value, and so is the value of a static or of an earlier
cell. -/
theorem CellSource.of_persistent {P : List (Decl .impure)} {base : Nat}
    {pointers : List (Name × Clight.Ident)}
    {filled : List (Name × Expr × Clight.Ident × Clight.Ident)} {words : List (Name × Nat)}
    {cell : Name × Expr × Clight.Ident × Clight.Ident} {code : Code .impure}
    (runs : ∀ value state, RootsReady base pointers filled value state → ∃ result last,
      Exec (Closing.Pack.machine P (Closing.tablesStored pointers filled value)) .empty
          (Source.Model.enter state) code (.returned result last) ∧
        Source.Model.leave state last = state ∧ GeneratedValueType result cell.2.1 ∧
          state.Persistent result) :
    CellSource P base pointers filled words cell code none := by
  intro value state roots _
  obtain ⟨result, last, execution, same, typed, persistent⟩ := runs value state roots
  refine ⟨result, last, state, execution, typed, ?_⟩
  rw [same]
  refine ⟨roots.graph, fun _ found lookup uncounted => ⟨found, lookup, uncounted⟩, ?_, nofun⟩
  cases result with
  | scalar => rfl
  | tagged => exact .tail (.tagged _ _ _) (.refl _ _)
  | heap address =>
      obtain ⟨_, lookup, uncounted⟩ := persistent address rfl
      exact .tail (.persistent lookup uncounted) (.refl _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
