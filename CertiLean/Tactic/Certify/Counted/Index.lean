/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NumberTrie
public import CertiLean.EndToEnd.Closing.Words
public import CertiLean.Tactic.Certify.Route.Externs
public import CertiLean.Tactic.Certify.Table.Route

import all CertiLean.EndToEnd.Config

/-!
# The table functions of a program

A claim of the counted route asks which C functions of the tables of standard externs a program defines
(`TablesDefined`). The tables have more than 200 operations and a C file has the functions of a few of
them, so to look each operation up in the program costs the kernel more than all other checks of a small
body. Here the program is looked up in the tables instead, once for a C file:

* `tableIndex` has the operations of all tables by the number of the identifier of their C name. It is a
  literal: only `mem_tableKeys` evaluates the names.
* `tablesCheck present entries` looks each function of `entries` up there: it is no operation, or one of
  `present`.
* `TableFunctions program present`: every operation whose C function the program defines is in `present`.
  `TableFunctions.of_check` gives it from `tablesCheck` at the functions that the C file adds to `lean.h`,
  since the helpers of CompCert and the header have no operation (`prelude_checked`).
* `nameIndex` has the Lean names of the operations. The claim also asks that no declaration of the module
  has one of them (`Closing.Input.declaresTable`), and `declaresTable_eq_false` looks each declaration up
  once instead of comparing its name with all of them.

All other questions are about the short list `present`: a table that the program does not define
(`TableFunctions.absent`), the operations without a refinement (`TableFunctions.missing`), and the
definitions themselves (`TablesDefined.of_functions`). At `present = []` they evaluate nothing. A second
claim about the same C file, such as the one of an initializer, asks them again of the same list.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp CallFamily RuntimeTable foreignCalls)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Header

/-! ## The operations by their places -/

/-- A table of standard externs. The foreign calls are one table here. -/
inductive TableName where
  | array
  | nat
  | exact
  | fixed (kind : RuntimeTable)
  | foreign
  deriving DecidableEq

/-- The C names of the operations of a table, in its order. -/
def TableName.symbols : TableName → List String
  | .array => ArrayOp.all.map ArrayOp.symbol
  | .nat => NatCallOp.all.map NatCallOp.symbol
  | .exact => ExactOp.all.map ExactOp.symbol
  | .fixed kind => kind.all.map kind.table.symbol
  | .foreign => foreignCalls.map (·.symbol)

/-- The tables. -/
def TableName.all : List TableName :=
  .array :: .nat :: .exact :: .foreign :: RuntimeTable.kinds.map .fixed

/-- Every table is in the list. -/
theorem TableName.mem_all (table : TableName) : table ∈ all := by
  cases table with
  | array | nat | exact | foreign => simp [all]
  | fixed kind => simpa [all] using kind.mem_kinds

/-- An operation by its place in a table. -/
structure TableKey where
  table : TableName
  place : Nat

/-- Compare the places first, which the kernel does in one step. -/
instance : BEq TableKey where
  beq a b := Nat.beq a.place b.place && a.table == b.table

instance : LawfulBEq TableKey where
  eq_of_beq {a b} same := by
    obtain ⟨place, table⟩ := Bool.and_eq_true_iff.mp same
    cases a; cases b
    cases Nat.eq_of_beq_eq_true place
    cases eq_of_beq table
    rfl
  rfl {a} := Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _, beq_self_eq_true _⟩

/-- The C name of an operation; none at a place past the end of the table. -/
def TableKey.symbol? (key : TableKey) : Option String :=
  key.table.symbols[key.place]?

/-- The operations of all tables with their C names. -/
def TableKey.entries : List (String × TableKey) :=
  TableName.all.flatMap fun table =>
    table.symbols.zipIdx.map fun (symbol, place) => (symbol, ⟨table, place⟩)

/-- Every operation is in the list. -/
theorem TableKey.mem_entries {key : TableKey} {symbol : String} (named : key.symbol? = some symbol) :
    (symbol, key) ∈ entries :=
  List.mem_flatMap.mpr ⟨key.table, key.table.mem_all, List.mem_map.mpr
    ⟨(symbol, key.place), List.mem_zipIdx_iff_getElem?.mpr named, rfl⟩⟩

/-! ## The index -/

meta section

deriving instance Lean.ToExpr for TableName
deriving instance Lean.ToExpr for TableKey

end

/-- **The operations by the number of the identifier of their C name**, in a tree by the remainder modulo
65521 (`KeyTrie.ofNumbers`). Several operations can have one C function. It is a literal, which the
interpreter computes when this module is elaborated. -/
def tableIndex : KeyTrie Nat (List TableKey) := by
  run_tac do
    let numbered := TableKey.entries.map fun (symbol, key) =>
      ((LP64ClightContext.sourceIdentifier symbol).number, key)
    let numbers := (numbered.map (·.1)).eraseDups
    let rows := numbers.map fun n => (n, numbered.filterMap fun (m, key) => if m == n then some key else none)
    let index : KeyTrie Nat (List TableKey) := .ofList (· % 65521) (KeyTrie.depthFor numbers.length) rows
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr index)

/-- The operations whose C name has the identifier with the number `n`. -/
def tableKeys (n : Nat) : List TableKey :=
  ((tableIndex.bucket (n % 65521)).lookup n).getD []

/-- The index has every operation. -/
theorem mem_tableKeys {key : TableKey} {symbol : String} (named : key.symbol? = some symbol) :
    key ∈ tableKeys (LP64ClightContext.sourceIdentifier symbol).number := by
  have checked : (TableKey.entries.all fun (symbol, key) =>
      (tableKeys (LP64ClightContext.sourceIdentifier symbol).number).contains key) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ (TableKey.mem_entries named))

/-! ## The functions of a program -/

/-- Whether every operation whose C function is among `entries` is in `present`. -/
def tablesCheck (present : List TableKey) (entries : List (Clight.Ident × Clight.GlobDef)) : Bool :=
  entries.all fun entry => match entry.2 with
    | .function _ => (tableKeys entry.1.number).all present.contains
    | _ => true

/-- The check finds every operation. -/
theorem mem_of_tablesCheck {present : List TableKey} {entries : List (Clight.Ident × Clight.GlobDef)}
    (checked : tablesCheck present entries = true) {key : TableKey} {symbol : String}
    (named : key.symbol? = some symbol) {fundef : Clight.Fundef}
    (member : (LP64ClightContext.sourceIdentifier symbol, .function fundef) ∈ entries) :
    key ∈ present :=
  List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked _ member) key (mem_tableKeys named))

/-- **The table functions of a program**: every operation whose C function the program defines is in
`present`. -/
def TableFunctions (program : CheckedProgram) (present : List TableKey) : Prop :=
  ∀ ⦃key : TableKey⦄ ⦃symbol : String⦄ ⦃fundef : Clight.Fundef⦄, key.symbol? = some symbol →
    (LP64ClightContext.sourceIdentifier symbol, .function fundef) ∈ program.input.definitions →
      key ∈ present

/-- The program of an input is its C file, with or without `lean_uint64_to_nat`
(`Closing.Input.withWords`). -/
def FileAndWords (input : Closing.Input) : Prop :=
  ∀ entry ∈ input.whole.definitions, entry ∈ input.file.definitions ∨ entry ∈ Closing.wordEntries

/-- The program of an input is its C file. -/
theorem FileAndWords.of_file {input : Closing.Input} (same : input.whole = input.file) :
    FileAndWords input :=
  fun _ member => .inl (same ▸ member)

/-- The program of an input is its C file with `lean_uint64_to_nat`. -/
theorem FileAndWords.of_words (input : Closing.Input) (inline : input.inlineClosure = true)
    (checked : Closing.wordsCheck input.evaluation = true) :
    FileAndWords (input.withWords inline checked) :=
  fun _ member => Clight.ProgramInput.mem_of_mem_merge (Closing.Input.agree_wordUnit inline checked)
    (Closing.wordUnit_nodup _) member

/-- The helpers of CompCert and the inline-closure header have no operation of a table. -/
private theorem prelude_checked :
    tablesCheck [] (lp64Helpers ++ lp64InlineClosureHeader.definitions) = true := by
  decide +kernel

/-- `lean_uint64_to_nat` and `lean_big_uint64_to_nat` are no operations of a table. -/
private theorem words_checked : tablesCheck [] Closing.wordEntries = true := by
  decide +kernel

/-- **The table functions of a program from one evaluation** at the definitions that the C file of `input`
adds to the header. The kernel evaluates it at `evaluation`, whose identifiers are written out. -/
theorem TableFunctions.of_check {input : Closing.Input} (inline : input.inlineClosure = true)
    (whole : FileAndWords input) {evaluation : Evaluation} (same : input.evaluation = evaluation)
    {present : List TableKey}
    (checked : tablesCheck present
      (evaluation.lowered.stringGlobals ++ evaluation.lowered.definitions) = true) :
    TableFunctions input.program present := by
  subst same
  intro key symbol fundef named member
  have none {entries : List (Clight.Ident × Clight.GlobDef)} (checked : tablesCheck [] entries = true)
      (member : (LP64ClightContext.sourceIdentifier symbol, .function fundef) ∈ entries) :
      key ∈ present :=
    absurd (mem_of_tablesCheck checked named member) List.not_mem_nil
  have own := mem_of_tablesCheck checked named (fundef := fundef)
  rcases whole _ member with inFile | word
  · rw [input.file_eq inline] at inFile
    rcases List.mem_append.mp inFile with inPrelude | lowered
    · rcases List.mem_append.mp inPrelude with inHelpers | header
      · rcases List.mem_append.mp inHelpers with helper | string
        · exact none prelude_checked (List.mem_append_left _ helper)
        · exact own (List.mem_append_left _ string)
      · exact none prelude_checked (List.mem_append_right _ header)
    · exact own (List.mem_append_right _
        ((Program.withoutRepeatedDeclarations_sublist _ _).subset lowered))
  · exact none words_checked word

variable {program : CheckedProgram} {present : List TableKey}

/-- A program defines no function at C names whose operations are not in `present`. -/
theorem TableFunctions.definesAny_eq_false (functions : TableFunctions program present)
    {symbols : List String}
    (apart : ∀ symbol ∈ symbols, ∃ key : TableKey, key.symbol? = some symbol ∧ key ∉ present) :
    definesAny symbols program = false := by
  refine Bool.eq_false_iff.mpr fun found => ?_
  obtain ⟨⟨identifier, definition⟩, member, hit⟩ := List.any_eq_true.mp found
  obtain ⟨kind, hit⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨symbol, listed, same⟩ := List.any_eq_true.mp hit
  obtain ⟨key, named, other⟩ := apart symbol listed
  obtain rfl : LP64ClightContext.sourceIdentifier symbol = identifier :=
    Clight.Positive.toNat_injective (beq_iff_eq.mp same)
  cases definition with
  | function fundef => exact other (functions named member)
  | _ => cases kind

/-- **A program defines no function of a table** without operations in `present`. -/
theorem TableFunctions.absent (functions : TableFunctions program present) (table : TableName)
    (none : (present.all fun key => !(key.table == table)) = true) :
    definesAny table.symbols program = false := by
  refine functions.definesAny_eq_false fun symbol listed => ?_
  obtain ⟨place, named⟩ := List.getElem?_of_mem listed
  refine ⟨⟨table, place⟩, named, fun member => ?_⟩
  have other := List.all_eq_true.mp none _ member
  simp at other

section Names

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- Whether the calls of an operation refine at the switches `need`, or all body checks exclude its family
(`RouteConfig.missing`). -/
def TableKey.supported (need : RouteConfig) (excluded : List Lean.Name) (key : TableKey) : Bool :=
  match key.table with
  | .array => ArrayOp.all[key.place]?.all need.hasArrayCall
  | .nat | .exact => true
  | .fixed kind => kind.all[key.place]?.all fun op =>
      (routeTable (.fixed kind)).has need op || excludedFamily excluded (.fixed kind)
  | .foreign => foreignCalls[key.place]?.all fun row =>
      ForeignCalls.supports need row || excluded.contains row.name

/-- **A program defines no operation without a refinement** when the route supports each one of
`present`. -/
theorem TableFunctions.missing (functions : TableFunctions program present) (need : RouteConfig)
    (excluded : List Lean.Name) (supported : present.all (·.supported need excluded) = true) :
    definesAny (need.missing excluded) program = false := by
  refine functions.definesAny_eq_false fun symbol listed => ?_
  have other {key : TableKey} (off : key.supported need excluded = false) : key ∉ present :=
    fun member => Bool.false_ne_true (off.symm.trans (List.all_eq_true.mp supported key member))
  rcases List.mem_append.mp listed with array | family
  · obtain ⟨op, kept, rfl⟩ := List.mem_map.mp array
    have off : need.hasArrayCall op = false := by simpa using (List.mem_filter.mp kept).2
    obtain ⟨place, found⟩ := List.getElem?_of_mem op.mem_all
    refine ⟨⟨.array, place⟩, ?_, other ?_⟩
    · simp [TableKey.symbol?, TableName.symbols, found]
    · simp [TableKey.supported, found, off]
  · obtain ⟨kind, -, listed⟩ := List.mem_flatMap.mp family
    split at listed
    · cases listed
    next active =>
    obtain ⟨op, kept, rfl⟩ := List.mem_map.mp listed
    have off : (routeTable kind).has need op = false := by simpa using (List.mem_filter.mp kept).2
    cases kind with
    | fixed kind =>
      have absent (op : kind.Op) (off : (routeTable (.fixed kind)).has need op = false) :
          ∃ key : TableKey, key.symbol? = some (kind.table.symbol op) ∧ key ∉ present := by
        obtain ⟨place, found⟩ := List.getElem?_of_mem (kind.mem_all op)
        refine ⟨⟨.fixed kind, place⟩, ?_, other ?_⟩
        · show ((kind.all.map kind.table.symbol)[place]?) = _
          exact List.getElem?_map.trans (congrArg (Option.map kind.table.symbol) found)
        · show (kind.all[place]?.all fun op =>
            (routeTable (.fixed kind)).has need op || excludedFamily excluded (.fixed kind)) = false
          exact (congrArg (Option.all _) found).trans
            (Bool.or_eq_false_iff.mpr ⟨off, Bool.eq_false_iff.mpr active⟩)
      exact absent op off
    | foreign row =>
      obtain ⟨place, found⟩ := List.getElem?_of_mem row.2
      have named : excluded.contains row.1.name = false := by
        refine Bool.eq_false_iff.mpr fun named => active ?_
        refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun _ _ => named⟩
        cases excluded with
        | nil => cases named
        | cons => rfl
      refine ⟨⟨.foreign, place⟩, ?_, other ?_⟩
      · simp [TableKey.symbol?, TableName.symbols, found, CallFamily.symbol]
      · have off : ForeignCalls.supports need row.1 = false := off
        show (foreignCalls[place]?.all fun row =>
          ForeignCalls.supports need row || excluded.contains row.name) = false
        rw [found, Option.all_some, off, named, Bool.or_false]

end Names

/-! ## The names of the declarations -/

section Declared

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Lean names of the operations of all tables, in a tree by `Name.index`. It is a literal, as
`tableIndex` is. -/
def nameIndex : KeyTrie Lean.Name Unit := by
  run_tac do
    let names := CertiLean.Runtime.Primitives.tableNames
    let index : KeyTrie Lean.Name Unit :=
      .ofList Name.index (KeyTrie.depthFor names.length) (names.map (·, ()))
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr index)

/-- Whether an operation of a table has the name `name`. -/
def isTableName (name : Lean.Name) : Bool :=
  ((nameIndex.bucket (Name.index name)).lookup name).isSome

/-- The index has the name of every operation. -/
theorem isTableName_of_mem {name : Lean.Name} (listed : name ∈ CertiLean.Runtime.Primitives.tableNames) :
    isTableName name = true := by
  have checked : CertiLean.Runtime.Primitives.tableNames.all isTableName = true := by decide +kernel
  exact List.all_eq_true.mp checked name listed

/-- **No declaration of a module has the name of an operation**, by one lookup for each declaration. -/
theorem declaresTable_eq_false {inputs : List Closing.Input}
    (none : (inputs.any fun member => isTableName member.declaration.name) = false) :
    Closing.Input.declaresTable inputs = false := by
  refine Bool.eq_false_iff.mpr fun found => ?_
  obtain ⟨member, listed, named⟩ := List.any_eq_true.mp found
  obtain ⟨name, operation, same⟩ := List.any_eq_true.mp named
  obtain rfl := eq_of_beq same
  exact Bool.false_ne_true (none.symm.trans
    (List.any_eq_true.mpr ⟨member, listed, isTableName_of_mem operation⟩))

end Declared

/-! ## The definitions -/

/-- What the kernel compares at an operation of the `Array` table or a foreign call: the program has its
external function. The other tables have checks of their own. -/
def TableKey.Defined (program : CheckedProgram) (key : TableKey) : Prop :=
  match key.table with
  | .array => ∃ op, ArrayOp.all[key.place]? = some op ∧
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (ArrayCall.callee op)
  | .foreign => ∃ row, foreignCalls[key.place]? = some row ∧
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier row.symbol) =
        some (ForeignCalls.callee row)
  | _ => True

/-- An operation of the `Array` table with its external function. -/
theorem TableKey.defined_array {place : Nat} (op : ArrayOp) (found : ArrayOp.all[place]? = some op)
    (same : functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
      some (ArrayCall.callee op)) : TableKey.Defined program ⟨.array, place⟩ :=
  ⟨op, found, same⟩

/-- A foreign call with its external function. -/
theorem TableKey.defined_foreign {place : Nat} (row : Source.Model.ForeignCall)
    (found : foreignCalls[place]? = some row)
    (same : functionAt program.input.definitions (LP64ClightContext.sourceIdentifier row.symbol) =
      some (ForeignCalls.callee row)) : TableKey.Defined program ⟨.foreign, place⟩ :=
  ⟨row, found, same⟩

/-- **`TablesDefined` from the table functions of the program.** Each table has no operation in `present` or
passes its own check, and the kernel compares the external functions of `present` in the `Array` table and
among the foreign calls. -/
theorem TablesDefined.of_functions {need : RouteConfig} {excluded : List Lean.Name}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (functions : TableFunctions program present)
    (callees : ∀ key ∈ present, key.Defined program)
    (nats : (present.all fun key => !(key.table == .nat)) = true ∨ NatExternal.Externals program)
    (exacts : (present.all fun key => !(key.table == .exact)) = true ∨ DivExact.Checks program)
    (fixed : ∀ kind : RuntimeTable, (present.all fun key => !(key.table == .fixed kind)) = true ∨
      (routeTable (.fixed kind)).Defined program)
    (missing : present.all (·.supported need excluded) = true) : TablesDefined need program excluded := by
  have array (op : ArrayOp) : (ArrayCallees.ofNodup program nodup).fundef op = none ∨
      (ArrayCallees.ofNodup program nodup).fundef op = some (ArrayCall.callee op) := by
    obtain ⟨place, found⟩ := List.getElem?_of_mem op.mem_all
    show functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = _
    cases defined : functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier op.symbol) with
    | none => exact .inl rfl
    | some fundef =>
      obtain ⟨_, same, callee⟩ := callees ⟨.array, place⟩ (functions
        (by simp [TableKey.symbol?, TableName.symbols, found]) (mem_of_functionAt defined))
      cases found.symm.trans same
      exact .inr (defined.symm.trans callee)
  refine .of_checks nodup (.inr (by constructor <;> exact array _)) (nats.imp_left (functions.absent .nat))
    (exacts.imp_left (functions.absent .exact)) (fun kind => ?_) (functions.missing need excluded missing)
  cases kind with
  | fixed kind => exact (fixed kind).imp_left (functions.absent (.fixed kind))
  | foreign row =>
    obtain ⟨place, found⟩ := List.getElem?_of_mem row.2
    refine .inr ?_
    show functionAt program.input.definitions (LP64ClightContext.sourceIdentifier row.1.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier row.1.symbol) = _
    cases defined : functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier row.1.symbol) with
    | none => exact .inl rfl
    | some fundef =>
      obtain ⟨_, same, callee⟩ := callees ⟨.foreign, place⟩ (functions
        (by simp [TableKey.symbol?, TableName.symbols, found]) (mem_of_functionAt defined))
      cases found.symm.trans same
      exact .inr (defined.symm.trans callee)

end CertiLean.CompCert.V318.Concrete.Runtime
