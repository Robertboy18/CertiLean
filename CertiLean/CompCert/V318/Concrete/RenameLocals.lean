/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Relocate

import all CertiLean.CompCert.V318.Concrete.Model

/-!
# A program with other names of local variables

`program.renameLocals renamings` is `program` with the parameters, local variables, temporaries and
labels of each of its functions renamed (`Clight.Function.renameLocals`), the function at the name
`name` by `renamings name`. When the renamings leave the names of the definitions of the program
alone (`Clight.Renaming.Fixes`), the two programs do the same:

* they have the same symbols (`Global.findSymbol_renameLocals`), the same initial memory
  (`Global.initialMemory_renameLocals`) and the same composite types, and at every block the same
  definition up to local names (`Global.findFunction_renameLocals`);
* **every call of a function runs in both, with the same result, the same final memory and the same
  traces** (`CheckedProgram.renameLocals_returning`), over every runtime. It is the simulation of
  `Concrete/Relocate.lean` where no block moves.

`SameCalls first second` is what a claim about calls needs of two programs to hold in one when it
holds in the other: the same composite types and symbols, and at each function pointer of one program
a function of the other with the same calls (`CallsMove`, `CallMoves`).
`SameCalls.renameLocals`: `program` and `program.renameLocals renamings` are such programs.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- **The program with its local names renamed, function by function**: the internal function at the
name `name` has its parameters, local variables, temporaries and labels renamed by `renamings name`.
The other definitions, the names and the order of the definitions, the composite types and the
public names stay. -/
def ProgramInput.renameLocals (renamings : Ident → Renaming) (program : ProgramInput) :
    ProgramInput :=
  { program with
    definitions := program.definitions.map fun entry =>
      (entry.1, entry.2.renameLocals (renamings entry.1)) }

/-- The inverse renamings take the renamed program back. -/
@[simp]
theorem ProgramInput.renameLocals_symm (renamings : Ident → Renaming) (program : ProgramInput) :
    (program.renameLocals renamings).renameLocals (fun name => (renamings name).symm) = program := by
  have definitions : ((program.renameLocals renamings).definitions.map fun entry =>
      (entry.1, entry.2.renameLocals (renamings entry.1).symm)) = program.definitions := by
    rw [renameLocals, List.map_map]
    refine (List.map_congr_left (g := id) fun entry _ => ?_).trans (List.map_id _)
    exact Prod.ext rfl (entry.2.renameLocals_symm (renamings entry.1))
  rw [renameLocals, definitions]
  rfl

/-- The renamings that change no name leave the program as it is. -/
@[simp]
theorem ProgramInput.renameLocals_refl (program : ProgramInput) :
    program.renameLocals (fun _ => .refl) = program := by
  have definitions : (program.definitions.map fun entry =>
      (entry.1, entry.2.renameLocals .refl)) = program.definitions := by
    refine (List.map_congr_left (g := id) fun entry _ => ?_).trans (List.map_id _)
    exact Prod.ext rfl entry.2.renameLocals_refl
  rw [renameLocals, definitions]

/-- The renamed program has the names of the definitions of the program, in the same order. -/
theorem ProgramInput.renameLocals_names (renamings : Ident → Renaming) (program : ProgramInput) :
    (program.renameLocals renamings).definitions.map Prod.fst = program.definitions.map Prod.fst := by
  rw [renameLocals, List.map_map]
  rfl

/-- A renaming leaves the names of the definitions of the renamed program alone exactly when it leaves
those of the program alone. -/
theorem Renaming.fixes_renameLocals {names : Renaming} {renamings : Ident → Renaming}
    {program : ProgramInput} : names.Fixes (program.renameLocals renamings) ↔ names.Fixes program :=
  ⟨fun fixes entry member =>
      fixes (entry.1, entry.2.renameLocals (renamings entry.1)) (List.mem_map.mpr ⟨entry, member, rfl⟩),
    fun fixes entry member => by
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact fixes original present⟩

end CertiLean.CompCert.V318.Clight

namespace CertiLean.CompCert.V318.Concrete

namespace Global

/-- The environment `second` has the symbols of `first`, and at each block of a definition of `first`
this definition with its local names renamed by a value of `renamings`. -/
private structure Environment.RenamedBy (renamings : Clight.Ident → Clight.Renaming)
    (first second : Environment) : Prop where
  symbols : second.symbolTable = first.symbolTable
  nextBlock : second.nextBlock = first.nextBlock
  definitions : ∀ block definition, first.definitionTable block = some definition →
    ∃ name, second.definitionTable block = some (definition.renameLocals (renamings name))

private theorem Environment.RenamedBy.add {renamings : Clight.Ident → Clight.Renaming}
    {first second : Environment} (renamed : first.RenamedBy renamings second)
    (entry : Clight.Ident × Clight.GlobDef) :
    (first.add entry).RenamedBy renamings
      (second.add (entry.1, entry.2.renameLocals (renamings entry.1))) where
  symbols := by
    unfold Environment.add
    dsimp only
    rw [renamed.symbols, renamed.nextBlock]
  nextBlock := congrArg FrontendHelpers.positiveSucc renamed.nextBlock
  definitions block definition found := by
    change (if block = first.nextBlock then some entry.2 else first.definitionTable block) =
      some definition at found
    show ∃ name, (if block = second.nextBlock then some (entry.2.renameLocals (renamings entry.1)) else
      second.definitionTable block) = _
    rw [renamed.nextBlock]
    by_cases last : block = first.nextBlock
    · rw [ite_eq_left last] at found ⊢
      obtain rfl := Option.some.inj found
      exact ⟨entry.1, rfl⟩
    · rw [ite_eq_right last] at found ⊢
      exact renamed.definitions block definition found

private theorem Environment.RenamedBy.foldl {renamings : Clight.Ident → Clight.Renaming}
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    ∀ {first second : Environment}, first.RenamedBy renamings second →
      (definitions.foldl Environment.add first).RenamedBy renamings
        ((definitions.map fun entry => (entry.1, entry.2.renameLocals (renamings entry.1))).foldl
          Environment.add second) := by
  induction definitions with
  | nil => exact id
  | cons entry _ inductionHypothesis =>
      exact fun renamed => inductionHypothesis (renamed.add entry)

private theorem renamedBy_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    (program : Clight.ProgramInput) :
    (ofProgram program).RenamedBy renamings (ofProgram (program.renameLocals renamings)) :=
  .foldl program.definitions ⟨rfl, rfl, fun _ _ found => nomatch found⟩

/-- The renamed program gives every identifier the block that the program gives it. -/
theorem findSymbol_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    (program : Clight.ProgramInput) (identifier : Clight.Ident) :
    (ofProgram (program.renameLocals renamings)).findSymbol identifier =
      (ofProgram program).findSymbol identifier :=
  congrFun (renamedBy_renameLocals renamings program).symbols identifier

/-- At the block of a function of the program the renamed program has this function with its local names
renamed. -/
theorem findFunctionPointer_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    {program : Clight.ProgramInput} {block : Block} {function : Clight.Fundef}
    (found : (ofProgram program).findFunctionPointer block = some function) :
    ∃ name, (ofProgram (program.renameLocals renamings)).findFunctionPointer block =
      some (function.renameLocals (renamings name)) := by
  unfold Environment.findFunctionPointer at found ⊢
  cases present : (ofProgram program).findDefinition block with
  | none => rw [present] at found; cases found
  | some definition =>
      obtain ⟨name, renamed⟩ :=
        (renamedBy_renameLocals renamings program).definitions block definition present
      change (ofProgram (program.renameLocals renamings)).findDefinition block = _ at renamed
      rw [present] at found
      rw [renamed]
      cases definition with
      | function definition =>
          obtain rfl := Option.some.inj found
          exact ⟨name, rfl⟩
      | «variable» => cases found

/-- Where the program has a function, the renamed program has it with its local names renamed. -/
theorem findFunction_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    {program : Clight.ProgramInput} {pointer : Value} {function : Clight.Fundef}
    (found : (ofProgram program).findFunction pointer = some function) :
    ∃ name, (ofProgram (program.renameLocals renamings)).findFunction pointer =
      some (function.renameLocals (renamings name)) := by
  cases pointer with
  | pointer block offset =>
      unfold Environment.findFunction at found ⊢
      by_cases zero : offset = Offset.zero
      · simp only [zero, ↓reduceIte] at found ⊢
        exact findFunctionPointer_renameLocals renamings found
      · simp only [zero, ↓reduceIte] at found
        cases found
  | _ => cases found

/-- The initializers of a variable read the environment at its symbols only. -/
private theorem storeInitDataList_of_symbols {first second : Environment}
    (symbols : second.symbolTable = first.symbolTable) (block : Block)
    (initializers : List Clight.InitData) :
    ∀ (memory : Memory.State) (offset : Int),
      storeInitDataList second block memory offset initializers =
        storeInitDataList first block memory offset initializers := by
  induction initializers with
  | nil => exact fun _ _ => rfl
  | cons initializer rest inductionHypothesis =>
      intro memory offset
      have one : storeInitData second memory block offset initializer =
          storeInitData first memory block offset initializer := by
        cases initializer with
        | addressOf identifier =>
            unfold storeInitData Environment.findSymbol
            rw [symbols]
        | _ => rfl
      simp only [storeInitDataList, one, inductionHypothesis]

private theorem allocateGlobals_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    {first second : Environment} (symbols : second.symbolTable = first.symbolTable)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    ∀ memory : Memory.State,
      allocateGlobals second memory
          (definitions.map fun entry => (entry.1, entry.2.renameLocals (renamings entry.1))) =
        allocateGlobals first memory definitions := by
  induction definitions with
  | nil => exact fun _ => rfl
  | cons entry _ inductionHypothesis =>
      intro memory
      have one : allocateGlobal second memory (entry.1, entry.2.renameLocals (renamings entry.1)) =
          allocateGlobal first memory entry := by
        obtain ⟨_, definition⟩ := entry
        cases definition with
        | function => rfl
        | «variable» =>
            simp only [allocateGlobal, Clight.GlobDef.renameLocals, storeInitDataList_of_symbols symbols]
      simp only [List.map_cons, allocateGlobals, one, inductionHypothesis]

/-- **The renamed program has the initial memory of the program.** -/
theorem initialMemory_renameLocals (renamings : Clight.Ident → Clight.Renaming)
    (program : Clight.ProgramInput) :
    initialMemory (program.renameLocals renamings) = initialMemory program :=
  allocateGlobals_renameLocals renamings (renamedBy_renameLocals renamings program).symbols
    program.definitions Memory.empty

end Global

/-- The checked program with its local names renamed, function by function
(`Clight.ProgramInput.renameLocals`). It has the composite types of the program. -/
def CheckedProgram.renameLocals (renamings : Clight.Ident → Clight.Renaming)
    (program : CheckedProgram) : CheckedProgram where
  input := program.input.renameLocals renamings
  composites := program.composites
  compositeCheck := program.compositeCheck

/-- The inverse renamings take the renamed program back. -/
@[simp]
theorem CheckedProgram.renameLocals_symm (renamings : Clight.Ident → Clight.Renaming)
    (program : CheckedProgram) :
    (program.renameLocals renamings).renameLocals (fun name => (renamings name).symm) = program := by
  obtain ⟨input, composites, check⟩ := program
  simp only [renameLocals, Clight.ProgramInput.renameLocals_symm]

/-- The renamings that change no name leave the program as it is. -/
@[simp]
theorem CheckedProgram.renameLocals_refl (program : CheckedProgram) :
    program.renameLocals (fun _ => .refl) = program := by
  obtain ⟨input, composites, check⟩ := program
  simp only [renameLocals, Clight.ProgramInput.renameLocals_refl]

section Calls

open ClightSemantics

variable {program : CheckedProgram} {renamings : Clight.Ident → Clight.Renaming}

/-- A program relates to the renamed program by the simulation where no block moves, at every
renaming of the function that runs which leaves the names of the definitions alone. -/
theorem StepRelocation.renameLocals (fixes : ∀ name, (renamings name).Fixes program.input)
    (runtime : Runtime.Interface) :
    StepRelocation id program (program.renameLocals renamings) runtime
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (functionEntry1 (clightModel (program.renameLocals renamings) runtime)
        (allocator (program.renameLocals renamings) runtime))
      (fun names => names.Fixes program.input) :=
  .ofRenamed rfl
    (fun identifier _ found =>
      (Global.findSymbol_renameLocals renamings program.input identifier).trans found)
    (fun _ fixed => fixed)
    (fun _ _ found =>
      have ⟨name, renamed⟩ := Global.findFunctionPointer_renameLocals renamings found
      ⟨renamings name, fixes name, renamed⟩)
    (externalCall_relocate_id runtime)

/-- **A call that returns in a program returns in the renamed program**: the function with its local
names renamed by `names` returns the same value from the same arguments and memory, in the same final
memory and with the same traces, over every runtime. The renamings leave the names of the definitions
of the program alone. -/
theorem CheckedProgram.renameLocals_returning
    (fixes : ∀ name, (renamings name).Fixes program.input) {names : Clight.Renaming}
    (fixed : names.Fixes program.input) {runtime : Runtime.Interface} {function : Clight.Fundef}
    {arguments : List Value} {memory finalMemory : Memory.State} {value : Value}
    {traces : List (clightModel program runtime).Trace}
    (run : Steps (clightModel program runtime)
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (.calling function arguments .stop memory) traces (.returning value .stop finalMemory)) :
    Steps (clightModel (program.renameLocals renamings) runtime)
      (functionEntry1 (clightModel (program.renameLocals renamings) runtime)
        (allocator (program.renameLocals renamings) runtime))
      (.calling (function.renameLocals names) arguments .stop memory) traces
      (.returning value .stop finalMemory) :=
  (StepRelocation.renameLocals fixes runtime).returning fixed run

/-- **A call that returns in the renamed program returns in the program**: the converse of
`CheckedProgram.renameLocals_returning`. -/
theorem CheckedProgram.returning_of_renameLocals
    (fixes : ∀ name, (renamings name).Fixes program.input) {names : Clight.Renaming}
    (fixed : names.Fixes program.input) {runtime : Runtime.Interface} {function : Clight.Fundef}
    {arguments : List Value} {memory finalMemory : Memory.State} {value : Value}
    {traces : List (clightModel (program.renameLocals renamings) runtime).Trace}
    (run : Steps (clightModel (program.renameLocals renamings) runtime)
      (functionEntry1 (clightModel (program.renameLocals renamings) runtime)
        (allocator (program.renameLocals renamings) runtime))
      (.calling function arguments .stop memory) traces (.returning value .stop finalMemory)) :
    Steps (clightModel program runtime)
      (functionEntry1 (clightModel program runtime) (allocator program runtime))
      (.calling (function.renameLocals names) arguments .stop memory) traces
      (.returning value .stop finalMemory) := by
  have back := CheckedProgram.renameLocals_returning (program := program.renameLocals renamings)
    (renamings := fun name => (renamings name).symm)
    (fun name => Clight.Renaming.fixes_renameLocals.mpr (fixes name).symm)
    (Clight.Renaming.fixes_renameLocals.mpr fixed) run
  rw [CheckedProgram.renameLocals_symm] at back
  exact back

/-- **The calls of `function` in `first` are calls of `other` in `second`**: the two functions have the
same type, and `other` returns in `second` each value that `function` returns in `first`, from the
same arguments and memory, in the same final memory and with the same traces, over every runtime. -/
structure CallMoves (first : CheckedProgram) (function : Clight.Function)
    (second : CheckedProgram) (other : Clight.Function) : Prop where
  type : functionType other = functionType function
  runs :
    ∀ (runtime : Runtime.Interface) (arguments : List Value) (memory : Memory.State)
      (traces : List runtime.Trace) (value : Value) (finalMemory : Memory.State),
      Steps (clightModel first runtime)
          (functionEntry1 (clightModel first runtime) (allocator first runtime))
          (.calling (.internal function) arguments .stop memory) traces
          (.returning value .stop finalMemory) →
        Steps (clightModel second runtime)
          (functionEntry1 (clightModel second runtime) (allocator second runtime))
          (.calling (.internal other) arguments .stop memory) traces
          (.returning value .stop finalMemory)

/-- The parameters of the two functions have the same types. -/
theorem CallMoves.parameterTypes {first second : CheckedProgram}
    {function other : Clight.Function} (moves : CallMoves first function second other) :
    other.parameters.map Prod.snd = function.parameters.map Prod.snd :=
  (Clight.CType.function.inj moves.type).1

/-- The calls of a function in a program are calls of the function with other local names in the
renamed program. -/
theorem CallMoves.renameLocals (fixes : ∀ name, (renamings name).Fixes program.input)
    {names : Clight.Renaming} (fixed : names.Fixes program.input) (function : Clight.Function) :
    CallMoves program function (program.renameLocals renamings) (function.renameLocals names) :=
  ⟨fundefType_renameLocals names (.internal function),
    fun _ _ _ _ _ _ run => CheckedProgram.renameLocals_returning fixes fixed run⟩

/-- The calls of a function in the renamed program are calls of the function with other local names in
the program. -/
theorem CallMoves.of_renameLocals (fixes : ∀ name, (renamings name).Fixes program.input)
    {names : Clight.Renaming} (fixed : names.Fixes program.input) (function : Clight.Function) :
    CallMoves (program.renameLocals renamings) function program (function.renameLocals names) :=
  ⟨fundefType_renameLocals names (.internal function),
    fun _ _ _ _ _ _ run => CheckedProgram.returning_of_renameLocals fixes fixed run⟩

/-- **The local names of a function do not matter**: in one program its calls are those of the function
with other local names. -/
theorem CallMoves.rename {names : Clight.Renaming} (fixed : names.Fixes program.input)
    (function : Clight.Function) :
    CallMoves program function program (function.renameLocals names) := by
  have moves := CallMoves.renameLocals (program := program) (renamings := fun _ => .refl)
    (fun _ => .refl _) fixed function
  rwa [CheckedProgram.renameLocals_refl] at moves

/-- **Every function of `first` has at its pointer a function of `second` with all of its calls**
(`CallMoves`). -/
def CallsMove (first second : CheckedProgram) : Prop :=
  ∀ ⦃pointer : Value⦄ ⦃function : Clight.Function⦄,
    (Global.ofProgram first.input).findFunction pointer = some (.internal function) →
      ∃ other, (Global.ofProgram second.input).findFunction pointer = some (.internal other) ∧
        CallMoves first function second other

/-- Where the program has a function, the renamed program has it with its local names renamed by one of
the renamings. -/
theorem CheckedProgram.findFunction_renameLocals (program : CheckedProgram) {pointer : Value}
    {function : Clight.Function}
    (found : (Global.ofProgram program.input).findFunction pointer = some (.internal function)) :
    ∃ name, (Global.ofProgram (program.renameLocals renamings).input).findFunction pointer =
      some (.internal (function.renameLocals (renamings name))) :=
  Global.findFunction_renameLocals renamings found

/-- Where the renamed program has a function, the program has it with its local names renamed by the
inverse of one of the renamings. -/
theorem CheckedProgram.findFunction_of_renameLocals (program : CheckedProgram) {pointer : Value}
    {function : Clight.Function}
    (found : (Global.ofProgram (program.renameLocals renamings).input).findFunction pointer =
      some (.internal function)) :
    ∃ name, (Global.ofProgram program.input).findFunction pointer =
      some (.internal (function.renameLocals (renamings name).symm)) := by
  have back := Global.findFunction_renameLocals (fun name => (renamings name).symm) found
  rw [show (program.renameLocals renamings).input = program.input.renameLocals renamings from rfl,
    Clight.ProgramInput.renameLocals_symm] at back
  exact back

/-- **Two programs with the same calls**: they have the same composite types and the same symbols,
define functions at the same names, and each function of one of them has at its pointer a function of
the other with the same calls (`CallsMove`). -/
structure SameCalls (first second : CheckedProgram) : Prop where
  composites : second.composites = first.composites
  symbols :
    ∀ identifier, (Global.ofProgram second.input).findSymbol identifier =
      (Global.ofProgram first.input).findSymbol identifier
  defined :
    ∀ identifier, (∃ fundef, (identifier, .function fundef) ∈ second.input.definitions) ↔
      ∃ fundef, (identifier, .function fundef) ∈ first.input.definitions
  calls : CallsMove first second
  back : CallsMove second first

theorem SameCalls.refl (program : CheckedProgram) : SameCalls program program :=
  have calls : CallsMove program program := fun _ function found =>
    ⟨function, found, rfl, fun _ _ _ _ _ _ run => run⟩
  ⟨rfl, fun _ => rfl, fun _ => .rfl, calls, calls⟩

theorem SameCalls.symm {first second : CheckedProgram} (same : SameCalls first second) :
    SameCalls second first :=
  ⟨same.composites.symm, fun identifier => (same.symbols identifier).symm,
    fun identifier => (same.defined identifier).symm, same.back, same.calls⟩

/-- **A program and the program with other local names have the same calls.** -/
theorem SameCalls.renameLocals (fixes : ∀ name, (renamings name).Fixes program.input) :
    SameCalls program (program.renameLocals renamings) where
  composites := rfl
  symbols := Global.findSymbol_renameLocals renamings program.input
  defined identifier := by
    constructor
    · rintro ⟨fundef, member⟩
      obtain ⟨⟨name, definition⟩, present, equal⟩ := List.mem_map.mp member
      obtain ⟨rfl, renamed⟩ := Prod.mk.inj equal
      cases definition with
      | function fundef => exact ⟨fundef, present⟩
      | «variable» => cases renamed
    · rintro ⟨fundef, member⟩
      exact ⟨fundef.renameLocals (renamings identifier), List.mem_map.mpr ⟨_, member, rfl⟩⟩
  calls _ function found :=
    have ⟨name, renamed⟩ := program.findFunction_renameLocals found
    ⟨_, renamed, .renameLocals fixes (fixes name) function⟩
  back _ function found :=
    have ⟨name, original⟩ := program.findFunction_of_renameLocals found
    ⟨_, original, .of_renameLocals fixes (fixes name).symm function⟩

end Calls

end CertiLean.CompCert.V318.Concrete
