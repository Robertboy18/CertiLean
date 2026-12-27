/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Certificate
public import CertiLean.Runtime.Object

/-!
# The `int (void)` process entry

CompCert's `Clight.initial_state` calls the function at `prog_main` with no arguments and
asks its type to be `int (void)`. The `main` Lean 4.37 emits (`EntryPointClight.mainDefinition`)
has the parameters `argc` and `argv` and passes `run_main` to the runtime function
`lean_run_main`. This file defines the zero-parameter function `zeroParameterMain` that a
certified Clight program adds next to the emitted C, which stays unchanged:

* its body starts with the declarations `int argc = 0;` and `char ** argv = (char **)0;`
  (`fixedArguments`), the values of the emitted parameters;
* the rest is the emitted body with every assignment of `lean_run_main(&f, a, b)` replaced
  by the assignment of the direct call `f(a, b)` (`directRunMain`).

`mainDefinition_body_agree` proves, for every entry `Program` and signedness, that the two
bodies agree statement by statement except that the one `lean_run_main(&run_main, argc, argv)`
assignment becomes `run_main(argc, argv)`. `lowerFunction_zeroParameterMain` proves that every
successful lowering of `zeroParameterMain` is an internal Clight function of type `int (void)`
with the default calling convention.

`callEntry callee temp function arguments` is the `int (void)` entry that calls the internal
function `function`, named `callee`, on the constants of the scalars `arguments`
(`scalarConstant`, at the Clight types `scalarCType`) into the temporary `temp` and returns it;
`EndToEnd.entryProgram_runs` runs it from every initial state.

Both entries are put in a program by the one construction `zeroParameterProgram`, which APPENDS
the entry at a fresh identifier and makes it the program's `main`: every definition of the
program keeps its block, so the renumbering from the program to the program with the entry is
the identity (`Concrete.StepRelocation.ofAppend`). `zeroParameterProgram_main` finds the entry at
`main` when the identifier is fresh, and `zeroParameterProgram_lookup_of_ne` finds every other
identifier's definition unchanged.

Neither entry is what the emitted C file contains. Lean's emitter prints the entry
`int main(int argc, char ** argv)`, which initializes the modules and passes `run_main` to
`lean_run_main` (`emitMainFnIfNeeded`, `src/lean/Lean/Compiler/LCNF/EmitC.lean:1084` of the
toolchain), and `lean_object* run_main(int argc, char ** argv)`, which calls the Lean `main`.
This module gives no bridge between that `main` and an `int (void)` entry of this file.
-/

@[expose] public section

namespace CertiLean.EmitC.EntryPointClight

open CertiLean.CompCert.V318

/--
The direct call of the callback of `lean_run_main(&f, a, b)`: `some (f(a, b))` when `value` is
a call of `lean_run_main` whose first argument is an address `&f` and which has three arguments,
`none` otherwise.
-/
def directRunMainCall? : Surface.Expr → Option Surface.Expr
  | .call function [.addressOf callback _, argc, argv] type =>
      match function with
      | .global name _ =>
          if name = "lean_run_main" then some (.call callback [argc, argv] type) else none
      | _ => none
  | _ => none

mutual
/--
`statement` with every assignment of `lean_run_main(&f, a, b)` replaced by the assignment of
`f(a, b)`, inside blocks, sequences, both branches of `if`, loop bodies and labels; `switch`
arms and every other statement stay.
-/
def directRunMain : Surface.Statement → Surface.Statement
  | .assign left right =>
      match directRunMainCall? right with
      | some call => .assign left call
      | none => .assign left right
  | .block body => .block (directRunMainList body)
  | .codeBlock body => .codeBlock (directRunMainList body)
  | .sequence body => .sequence (directRunMainList body)
  | .ifThenElse style condition thenBranch elseBranch =>
      .ifThenElse style condition (directRunMain thenBranch) (directRunMain elseBranch)
  | .whileLoop condition body => .whileLoop condition (directRunMain body)
  | .label name body => .label name (directRunMainList body)
  | statement => statement

/-- `directRunMain` applied to each statement of `body`. -/
def directRunMainList : List Surface.Statement → List Surface.Statement
  | [] => []
  | statement :: rest => directRunMain statement :: directRunMainList rest
end

/-- The fixed process arguments: `argc` is `0` and `argv` is the null pointer `(char **)0`. -/
def fixedArguments (signedness : Clight.Signedness) : List Surface.Expr :=
  [integer 0, .cast (argumentVector signedness) (integer 0)]

/--
The declarations `T x = v;` of the named `parameters` with the `values`, in order; unnamed
parameters and parameters without a value declare nothing.
-/
def declareParameters :
    List Surface.Parameter → List Surface.Expr → List Surface.Statement
  | { type, name := some name } :: parameters, value :: values =>
      .declare .automatic type name (some (.expression value)) ::
        declareParameters parameters values
  | _ :: parameters, _ :: values => declareParameters parameters values
  | _, _ => []

/-- The C name of the zero-parameter entry. -/
def zeroParameterMainName : String := "certilean_entry"

/--
The function `int certilean_entry(void)`: the declarations of the emitted parameters with
`fixedArguments`, then the emitted body of `main` under `directRunMain`.
-/
def zeroParameterMain (program : Program) (signedness : Clight.Signedness) :
    Surface.FunctionDefinition where
  linkage := .plain
  result := (mainDefinition program signedness).result
  name := zeroParameterMainName
  parameters := []
  emptyParameterStyle := .void
  body :=
    declareParameters (mainDefinition program signedness).parameters (fixedArguments signedness) ++
      directRunMainList (mainDefinition program signedness).body

/--
The bodies of `main` and `zeroParameterMain` agree statement by statement except the named
replacements: for every entry program and signedness, the body of `main` is
`before ++ [if (ok) { inner; res = lean_run_main(&run_main, argc, argv); }] ++ after`, and the
body of `zeroParameterMain` is `int argc = 0; char ** argv = (char **)0;` followed by
`before ++ [if (ok) { inner; res = run_main(argc, argv); }] ++ after`.
-/
theorem mainDefinition_body_agree (program : Program) (signedness : Clight.Signedness) :
    ∃ before inner after condition,
      (mainDefinition program signedness).body =
          before ++
            [.ifThenElse .compact condition
              (.block (inner ++
                [.assign resultValue
                  (Direct.runtimeCall "lean_run_main" objectPointer
                    [.addressOf (global "run_main" (runMainType signedness))
                        (.pointer (runMainType signedness)),
                      argcValue, argvValue signedness])]))
              .skip] ++
            after ∧
      (zeroParameterMain program signedness).body =
          [.declare .automatic signedInt "argc" (some (.expression (integer 0))),
            .declare .automatic (argumentVector signedness) "argv"
              (some (.expression (.cast (argumentVector signedness) (integer 0))))] ++
          before ++
            [.ifThenElse .compact condition
              (.block (inner ++
                [.assign resultValue
                  (.call (global "run_main" (runMainType signedness))
                    [argcValue, argvValue signedness] objectPointer)]))
              .skip] ++
            after :=
  ⟨(mainDefinition program signedness).body.take 4,
    [.expression (Direct.runtimeCall "lean_dec_ref" .void [resultValue]),
      .expression (Direct.runtimeCall "lean_init_task_manager" .void [])],
    (mainDefinition program signedness).body.drop 5,
    Direct.runtimeCall "lean_io_result_is_ok" .bool [resultValue],
    rfl, rfl⟩

/--
Every successful lowering of `zeroParameterMain` is a Clight function with no parameters, of
type `int (void)` with the default calling convention: the type CompCert's `initial_state`
asks of the function at `prog_main`.
-/
theorem lowerFunction_zeroParameterMain
    {context : ToClight.Context} {program : Program} {signedness : Clight.Signedness}
    {stringTable : ToClight.StringTable} {lowered : ToClight.LoweredFunction}
    (lowering :
      ToClight.lowerFunction context (zeroParameterMain program signedness) stringTable =
        .ok lowered) :
    lowered.function.parameters = [] ∧
      ClightSemantics.functionType lowered.function =
        .function [] (.int .i32 .signed Clight.noAttr) Clight.defaultCallingConvention :=
  ⟨List.eq_nil_of_length_eq_zero (Program.lowerFunction_parameterCount lowering),
    Program.lowerFunction_functionType rfl (by rw [ToClight.ofType.eq_def]; rfl) lowering⟩

/-! ## The entry that calls one function on fixed scalars -/

/-- The Clight type of the value of a scalar on the LP64 target: `uint8_t`, `uint16_t`,
`uint32_t` for the narrow integers, `uint64_t` for `UInt64` and `USize`, `double` and `float`
for the two floating-point scalars (the types of `ScalarClight`). -/
def scalarCType : CertiLean.Runtime.Scalar → Clight.CType
  | .uint8 _ => ScalarClight.uint8Type
  | .uint16 _ => ScalarClight.uint16Type
  | .uint32 _ => ScalarClight.uint32Type
  | .uint64 _ | .usize _ => ScalarClight.uint64Type
  | .floatBits _ => ScalarClight.float64Type
  | .float32Bits _ => ScalarClight.float32Type

/-- The Clight constant of a scalar, of type `scalarCType`: an `int` constant for the narrow
integers (zero-extended), a `long` constant for `UInt64` and `USize`, a `double` or `float`
constant for the floating-point scalars. -/
def scalarConstant : CertiLean.Runtime.Scalar → Clight.Expr
  | .uint8 value => .constInt value.toUInt32 ScalarClight.uint8Type
  | .uint16 value => .constInt value.toUInt32 ScalarClight.uint16Type
  | .uint32 value => .constInt value ScalarClight.uint32Type
  | .uint64 value => .constLong value ScalarClight.uint64Type
  | .usize value => .constLong value ScalarClight.uint64Type
  | .floatBits bits => .constFloat bits ScalarClight.float64Type
  | .float32Bits bits => .constSingle bits ScalarClight.float32Type

/--
The entry `int certilean_entry(void) { temp = callee(c₁, …, cₙ); return temp; }`: the Clight
function of type `int (void)` with no variables and the one temporary `temp` of the return type
of `function`, whose body calls the function `function` named by the global `callee` (at its
type `ClightSemantics.functionType function`) on the constants `scalarConstant` of `arguments`
into `temp`, and returns `temp`, converted to `int`.
-/
def callEntry (callee temp : Clight.Ident) (function : Clight.Function)
    (arguments : List CertiLean.Runtime.Scalar) : Clight.Function where
  returnType := .int .i32 .signed Clight.noAttr
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(temp, function.returnType)]
  body :=
    .sequence
      (.sequence .skip
        (.call (some temp) (.variable callee (ClightSemantics.functionType function))
          (arguments.map scalarConstant)))
      (.sequence .skip (.return (some (.tempVariable temp function.returnType))))

/-! ## The program with an entry -/

/--
The program `input` with the internal function `function` APPENDED at `identifier` to its
definitions and made its `main`; the definitions of `input`, the composite types and the public
names stay. Appending keeps the block of every definition of `input` in the global environment
(`Global.ofProgram`): the entry takes the next block (`EndToEnd.ofProgram_zeroParameterProgram`),
so the renumbering from `input` is the identity (`Concrete.StepRelocation.ofAppend`). Both entries
use it: the lowered `zeroParameterMain` and `callEntry`.
-/
def zeroParameterProgram (input : Clight.ProgramInput) (identifier : Clight.Ident)
    (function : Clight.Function) : Clight.ProgramInput where
  compositeTypes := input.compositeTypes
  definitions := input.definitions ++ [(identifier, .function (.internal function))]
  publicNames := input.publicNames
  main := identifier

/-- The `main` of `zeroParameterProgram input identifier function` is `identifier`, at which its
definitions hold the internal function `function` when `identifier` names no definition of
`input`. -/
theorem zeroParameterProgram_main (input : Clight.ProgramInput) (identifier : Clight.Ident)
    (function : Clight.Function) (fresh : identifier ∉ input.definitions.map Prod.fst) :
    (zeroParameterProgram input identifier function).main = identifier ∧
      (zeroParameterProgram input identifier function).definitions.lookup identifier =
        some (.function (.internal function)) := by
  refine ⟨rfl, ?_⟩
  show List.lookup identifier (input.definitions ++ [(identifier, _)]) = _
  revert fresh
  induction input.definitions with
  | nil => exact fun _ => List.lookup_cons_self
  | cons entry rest inductionHypothesis =>
      intro fresh
      obtain ⟨name, definition⟩ := entry
      have parts : identifier ≠ name ∧ identifier ∉ rest.map Prod.fst := by simpa using fresh
      rw [List.cons_append, List.lookup_cons, beq_false_of_ne parts.1]
      exact inductionHypothesis parts.2

/-- Every identifier other than the entry's has in `zeroParameterProgram input identifier function`
the definition it has in `input`. -/
theorem zeroParameterProgram_lookup_of_ne {input : Clight.ProgramInput} {identifier : Clight.Ident}
    {function : Clight.Function} {name : Clight.Ident} (different : name ≠ identifier) :
    (zeroParameterProgram input identifier function).definitions.lookup name =
      input.definitions.lookup name := by
  show List.lookup name (input.definitions ++ [(identifier, _)]) = _
  induction input.definitions with
  | nil =>
      show List.lookup name [(identifier, _)] = none
      rw [List.lookup_cons, beq_false_of_ne different]
      rfl
  | cons entry rest inductionHypothesis =>
      obtain ⟨key, definition⟩ := entry
      rw [List.cons_append, List.lookup_cons, List.lookup_cons, inductionHypothesis]

end CertiLean.EmitC.EntryPointClight
