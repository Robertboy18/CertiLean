/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Counted.Externs
import CertiLean.EndToEnd.Closing.Route.CellIndex
import CertiLean.EndToEnd.Closing.Route.KernelForm
import CertiLean.EndToEnd.Closing.Once.Place
import CertiLean.Contract.Route.Body

namespace CertiLeanTest.Certify.SharedChecks

open CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete.Runtime

/-- The reference may be any checked entry in the same recording, even
when the current function has different parameters and local variables. -/
example (input reader : Closing.Input) (same : input.recording = reader.recording)
    (ready : reader.RouteCalleeReady) (own : input.entryChecksWithNames true = true) :
    input.RouteCalleeReady := by
  apply input.of_checkedRecording reader same rfl ready
  rwa [Closing.Input.withEvaluation_eq]

/-- At other switches and other excluded names the check never consults the program again: it asks for the
refinements of the operations `present`, which are all that the program defines. -/
example {need next : RouteConfig} {program : CertiLean.CompCert.V318.Concrete.CheckedProgram}
    {excluded omitted : List Lean.Name} {present : List TableKey} (checked : TablesDefined need program excluded)
    (functions : TableFunctions program present)
    (supported : present.all (·.supported next omitted) = true) : TablesDefined next program omitted :=
  checked.restrict next omitted (functions.missing next omitted supported)

/-- A program without an operation of the tables needs no computation at all. -/
example {need next : RouteConfig} {program : CertiLean.CompCert.V318.Concrete.CheckedProgram}
    {excluded omitted : List Lean.Name} (checked : TablesDefined need program excluded)
    (functions : TableFunctions program []) : TablesDefined next program omitted :=
  checked.restrict next omitted (functions.missing next omitted rfl)

/-- The index of the names has every operation, so a module that declares one of them does not pass, and no
other name of the same namespaces. -/
example : (CertiLean.Runtime.Primitives.tableNames.all isTableName &&
    [`Array, `Array.pushed, `push, `Array.push._redArg, .num `Array.push 0, .anonymous].all
      (!isTableName ·)) = true := by
  decide +kernel

/-- The index of the modeled externs has each of them. It has no name that begins one or that one begins, and not
`Nat.Bed`, which has the number of `Nat.add`. -/
example : CertiLean.Source.primNames.all Closing.Input.isPrimName = true ∧
    [`Nat.ad, `Nat.addx, `Nat.add.x, .num `Nat.add 0, `Nat, `add, .anonymous, `Nat.Bed].all
      (!Closing.Input.isPrimName ·) = true ∧
    CertiLean.EmitC.Name.index `Nat.Bed = CertiLean.EmitC.Name.index `Nat.add := by
  decide +kernel

/-- The index of the variables in scope has each of them. It has no other variable, also when that one has the number or
the leaf of a variable in scope, no number, or a larger number than all of them. -/
example :
    (let scope := [`y, .num `_uniq 1, .num `_uniq 65, .num `_x 1].map Lean.FVarId.mk
    scope.all (CertiLean.EmitC.containsVariable scope) &&
      [`z, .num `_uniq 2, .num `_uniq 129, .num `_y 1, .anonymous].all
        (!CertiLean.EmitC.containsVariable scope ⟨·⟩)) = true := by
  decide +kernel

open CertiLean.CompCert.V318.Clight

private def slot : GlobDef := .variable ⟨.pointer .void {}, [.int64 0], false, false⟩

private def state (value : UInt32) : GlobDef :=
  .variable ⟨.array (.int .i32 .unsigned {}) 2 {}, [.int32 value, .int32 0], false, false⟩

/-- The initialized slot and cell pass the original check by indexed lookup. -/
example : OnceStatics.cellsDefinedCheck [(.one, slot), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = true :=
  OnceStatics.of_indexedCells _ _ _ rfl

-- A second definition with a zero state cannot hide the first, warm one.
example : OnceStatics.indexedCells
    [(.one, slot), (.bit0 .one, state 1), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = false := by rfl

/-- The definitions at two places are enough for the check when the names of the list are distinct. -/
example : OnceStatics.cellsDefinedCheck [(.bit1 .one, slot), (.one, slot), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = true :=
  OnceStatics.cellsDefinedCheck_of_places (by decide) [1, 2] rfl

-- They are not when a name is there twice: the check passes on the places 0 and 2 of this list, and fails on the list.
example : OnceStatics.cellsDefinedCheck [(.one, slot), (.bit0 .one, state 1), (.bit0 .one, state 0)]
    [(`cell, .one, .bit0 .one)] (fun _ => .int64) = false := by rfl

/-- A declaration of an external function. -/
private def external : GlobDef :=
  .function (.external (.external "f" { arguments := [], result := .void }) [] .void {})

/-- The check of the names of a file by their numbers, after a prelude that declares `external` with the number 3. -/
private def distinctNames (strings : List Ident) (definitions : List (Ident × GlobDef)) : Bool :=
  Evaluation.globalNumbersCheck [(.bit1 .one, external)] (CertiLean.EmitC.KeyTrie.ofNumbers [3]) definitions
    (strings.map Positive.number) ((definitions.map Prod.fst).map Positive.number)

/-- A file may declare a function of the prelude again. It has no name twice, as a string or a definition, and no other
definition with a name of the prelude. -/
example : distinctNames [.one] [(.bit0 .one, slot), (.bit1 .one, external)] = true ∧
    distinctNames [] [(.one, slot), (.one, slot)] = false ∧ distinctNames [.one] [(.one, slot)] = false ∧
    distinctNames [] [(.bit1 .one, slot)] = false ∧ distinctNames [.bit1 .one] [] = false := by
  decide +kernel

section

open Lean Compiler.LCNF

/-- The constructor component precedes any hygiene suffix. A generated
auxiliary constructor shares its key with its ordinary counterpart. -/
private def generated (base : Name) (scope : MacroScope) : Name :=
  addMacroScope `Fixture base scope

private def siblings (right : Name) : Bool :=
  let x : FVarId := ⟨`slot⟩
  let c : Cases .impure := .mk (generated `Choice 1) ImpureType.object x #[
    .ctorAlt ⟨generated `Choice.left 1, 0, 1, 0, 0⟩ (.return x),
    .ctorAlt ⟨right, 1, 1, 0, 0⟩ (.return x)]
  casesCheck (bodyGlobals (.cases c)) c

example : siblings (generated `Choice.right 1) = true ∧
    siblings (generated `Choice.right._impl 1) = true ∧
    constructorTypeKey `Choice.right._impl = `Choice := by
  decide +kernel

-- Neither the same spelling in a separate expansion nor a different
-- family in the same expansion shares the table of tags.
example : siblings (generated `Choice.right 2) = false ∧
    siblings (generated `Other.right 1) = false := by
  decide +kernel

end

end CertiLeanTest.Certify.SharedChecks
