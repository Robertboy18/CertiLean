/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.EntryCheck
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Simulation.Concrete.Data.GeneratedClosures

/-!
# A Boolean check of the entry run of a function that calls internal functions (every program)

**Scope.** `EntryCheck.check` covers the bodies of the closed fragments, which call no function.
This module covers the bodies of the `calls` route of certify: scalar arguments and a scalar
result, as there, and a body built from `skip`, `t = e`, `x = e` for a scalar local variable `x`,
`first; second`, labels, `if (c) a else b`, `switch (d) { cases }` whose selected case returns
(the `switch` that the emitter gives a `cases` with three or more alternatives,
`EmitC.Direct.emitCaseAlternatives`: its arms are the codes of the alternatives, with no
`break`), `return e` and calls `t = g(args)` of internal functions `g` of the lowered file
(generated functions and the functions of `lean.h` whose bodies the lowered file takes from
`UIntHeaderClight.definitions`), whose bodies are of the same forms; the expressions are those of
`Runtime.Header.Inline.evalExpr?` (constants, variables, temporaries, unary and binary
operations, casts). A call of an external function (a runtime call), a loop, a `goto`, a `break`
and a `switch` whose selected case does not return are outside it.

**The run is computed.** `runStmt lookup composites fuel function var known s pending` runs the
statement `s`, followed by `pending`, from the variables `var` and the temporaries `known` (a
list, the first pair at an identifier giving its value), with the scalar operations of the
concrete model at `Scalar.noValidPointer composites` (no pointer is valid) and the memory `()`,
and returns the value of the `return` it reaches: a call `t = g(args)` evaluates the arguments,
checks the frame of `g` on them (`nestedFrame?`: `entered`, that is distinct parameter and
variable names, scalar parameter types, as many values, each canonical for its type, with the
reader `parameterValue?`; or else the same with by-value parameter types, read at their declared
types by `declaredParameterValue?`) and runs the body of `g`. The
`fuel` bounds the depth of the recursion, not the number of steps: every recursive call of
`runStmt` takes one unit, and at a call the body of `g` and the rest of the caller each get the
whole remaining fuel. `none` when it runs out or a form is outside the scope.

**Soundness.** `runStmt_sound`: a `some w` of `runStmt` is a derivation of
`Runtime.Header.Inline.CallsReturn`, from every temporaries in which `known` is overlaid
(`overlay`), when `lookup` finds only internal definitions of the program and the program's
definition names are distinct; `callRun_sound`: a `some w` of the entry check and the run of the
body gives `Computes` (by `computes_of_callsReturn`). The operations at
`Scalar.noValidPointer composites` give their value at every context with the composite
environment `composites` and every memory (`Scalar.cast_of_noValidPointer`,
`Scalar.binary_of_noValidPointer`, ...): a run that tests no pointer is a run in every memory.

**More fuel, one value.** A `some w` of `runStmt` (of `callRun`) at a fuel is its value at every
larger fuel (`runStmt_mono`, `callRun_mono`): the fuel only bounds the depth of the recursion.
`eq_of_computes_of_returnsAt`: when the functions of a set `S` call only functions of `S`
(`ClightSemantics.CallsClosed`) and `function` is one of them, a value that a call of `function`
`Computes` is the Clight value of every result it returns (`ReturnsAt`), since a step of the
concrete model from a state that calls no external function is deterministic.

**The certificate is data** (`Certificate`): the recording, the flags `inlineClosure` and
`filtered`, the index of the function and the fuel, with no proof field. `check input callee
entry function arguments result word c` holds when the pipeline evaluates on the recording and
its checks pass (`EntryCheck.inputOf`, as for `EntryCheck.check`), the lowered definitions name
the function at its identifier (`EntryCheck.memberCheck`), `entry` names no definition of the
program, the Clight parameter types are the `scalarCType` of `arguments`, the run of the
function on the Clight values of `arguments` (`callRun`, over the internal functions of the
lowered file and the composite environment of the program) is the Clight value of `result`, the
cast of that value from the return type to `int` is `word` (`EntryCheck.wordCheck`), and
`input`, `callee` and `function` are the target of the certificate. `check_sound` proves from
`check … = true` alone the statement of `EntryCheck.check_sound`: every checked program whose
input is `input` with the entry `callEntry callee temp function arguments` appended as `main`
runs, at every runtime interface, from every initial state to a final state with the word
`word` (`RunsToFinal`). It holds at every
certificate, not one program. `result` is the value the C function returns; that it is the Lean
function's value on `arguments` is the row's `f.certified.returns`, not this check.

**From an `EntryCheck` certificate.** `EntryCheck.Certificate.toCalls c fuel` has the recording, the
flags and the index of `c` and the fuel `fuel` (`toCalls_input?`). When `EntryCheck.check` holds at
`c`, a run of `callRun` at its input gives `check` at `c.toCalls fuel`: at the value of `result`
(`check_of_entryCheck`), at any value at a call-free body (`check_of_entryCheck_of_callFree`) or at
one whose calls stay in a closed set (`closedCheck`, `check_of_entryCheck_of_closedCheck`). The run
is a theorem at a call-free body (`check_of_check`); the call segments are in `CallSteps`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Scalar

/-! ## Scalar operations in a memory with no valid pointer

At `noValidPointer composites` no pointer is valid, so an operation that tests a pointer
(`Context.weakValidPointer`, `pointerCompare`) gives `none` or the answer of an invalid pointer
there. Every `some` value of an operation at `noValidPointer context.composites` and the memory
`()` is its value at `context` in every memory. -/

/-- The scalar context with the composite environment `composites` in which no pointer is valid. -/
def noValidPointer (composites : CompositeEnvironment) : Context Unit where
  composites := composites
  validPointer := fun _ _ _ => false

/-- A `some` value of `cast` at `noValidPointer context.composites` and the memory `()` is its value
at `context` in every memory. -/
theorem cast_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {value : Value} {source target : Clight.CType} {result : Value}
    (h : cast (noValidPointer context.composites) value source target () = some result) :
    cast context value source target memory = some result := by
  unfold cast at h ⊢
  split at h <;> (try split at h) <;> simp_all [Context.weakValidPointer, noValidPointer]

/-- A `some` truth value of `boolValue` at `noValidPointer context.composites` and the memory `()`
is its value at `context` in every memory. -/
theorem boolValue_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {value : Value} {type : Clight.CType} {result : Bool}
    (h : boolValue (noValidPointer context.composites) value type () = some result) :
    boolValue context value type memory = some result := by
  unfold boolValue at h ⊢
  split at h <;> (try split at h) <;> simp_all [Context.weakValidPointer, noValidPointer]

/-- A `some` value of `unary` at `noValidPointer context.composites` and the memory `()` is its
value at `context` in every memory. -/
theorem unary_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {operation : Clight.UnaryOperation} {value : Value} {type : Clight.CType} {result : Value}
    (h : unary (noValidPointer context.composites) operation value type () = some result) :
    unary context operation value type memory = some result := by
  cases operation <;> simp only [unary, notBool, Option.map_eq_some_iff] at h ⊢
  · obtain ⟨truth, h, rfl⟩ := h
    exact ⟨truth, boolValue_of_noValidPointer context memory h, rfl⟩
  all_goals exact h

/-- A `some` answer of `pointerCompare` at `noValidPointer context.composites` and the memory `()`
is its answer at `context` in every memory. -/
theorem pointerCompare_of_noValidPointer {Memory : Type} (context : Context Memory)
    (memory : Memory) {comparison : Comparison} {left right : Value} {result : Bool}
    (h : pointerCompare (noValidPointer context.composites) () comparison left right =
      some result) :
    pointerCompare context memory comparison left right = some result := by
  unfold pointerCompare at h ⊢
  split at h <;> (try split at h) <;> (try split at h) <;>
    simp_all [Context.weakValidPointer, noValidPointer]

/-- A `some` value of `binaryArithmetic` at `noValidPointer context.composites` and the memory `()`
is its value at `context` in every memory. -/
theorem binaryArithmetic_of_noValidPointer {Memory : Type} (context : Context Memory)
    (memory : Memory) {operation : Clight.BinaryOperation} {left right : Value}
    {leftType rightType : Clight.CType} {result : Value}
    (h : binaryArithmetic (noValidPointer context.composites) operation
      left leftType right rightType () = some result) :
    binaryArithmetic context operation left leftType right rightType memory = some result := by
  unfold binaryArithmetic at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i convertedLeft convertedRight hl hr
    rw [cast_of_noValidPointer context memory hl, cast_of_noValidPointer context memory hr]
    exact h
  · simp at h

/-- A `some` value of `add` at `noValidPointer context.composites` and the memory `()` is its value
at `context` in every memory. -/
theorem add_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {left right : Value} {leftType rightType : Clight.CType} {result : Value}
    (h : add (noValidPointer context.composites) left leftType right rightType () =
      some result) :
    add context left leftType right rightType memory = some result := by
  unfold add at h ⊢
  split at h
  all_goals first | exact h | exact binaryArithmetic_of_noValidPointer context memory h

/-- A `some` value of `subtract` at `noValidPointer context.composites` and the memory `()` is its
value at `context` in every memory. -/
theorem subtract_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {left right : Value} {leftType rightType : Clight.CType} {result : Value}
    (h : subtract (noValidPointer context.composites) left leftType right rightType () =
      some result) :
    subtract context left leftType right rightType memory = some result := by
  unfold subtract at h ⊢
  split at h
  all_goals first | exact h | exact binaryArithmetic_of_noValidPointer context memory h

/-- A `some` value of a pointer comparison (`pointerCompare` mapped through `valueOfBool`) at
`noValidPointer context.composites` and the memory `()` is its value at `context` in every
memory. -/
theorem comparePointers_of_noValidPointer {Memory : Type} (context : Context Memory)
    (memory : Memory) {comparison : Comparison} {left right : Value} {result : Value}
    (h : (pointerCompare (noValidPointer context.composites) () comparison left right).map
      valueOfBool = some result) :
    (pointerCompare context memory comparison left right).map valueOfBool = some result := by
  obtain ⟨truth, compared, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [pointerCompare_of_noValidPointer context memory compared]
  rfl

/-- A `some` value of `compare` at `noValidPointer context.composites` and the memory `()` is its
value at `context` in every memory. -/
theorem compare_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {comparison : Comparison} {left right : Value} {leftType rightType : Clight.CType}
    {result : Value}
    (h : compare (noValidPointer context.composites) comparison left leftType right rightType () =
      some result) :
    compare context comparison left leftType right rightType memory = some result := by
  unfold compare at h ⊢
  dsimp only at h ⊢
  split at h <;> (try split at h) <;> first
    | exact comparePointers_of_noValidPointer context memory h
    | exact binaryArithmetic_of_noValidPointer context memory h
    | simp at h

/-- A `some` value of `binary` at `noValidPointer context.composites` and the memory `()` is its
value at `context` in every memory (every binary operation: through `add`, `subtract`,
`binaryArithmetic` and `compare`, and the shifts through `shift`, which reads neither). -/
theorem binary_of_noValidPointer {Memory : Type} (context : Context Memory) (memory : Memory)
    {operation : Clight.BinaryOperation} {left right : Value} {leftType rightType : Clight.CType}
    {result : Value}
    (h : binary (noValidPointer context.composites) operation left leftType right rightType () =
      some result) :
    binary context operation left leftType right rightType memory = some result := by
  cases operation <;> simp only [binary, comparisonOfOperation] at h ⊢
  · exact add_of_noValidPointer context memory h
  · exact subtract_of_noValidPointer context memory h
  all_goals first
    | exact binaryArithmetic_of_noValidPointer context memory h
    | exact h
    | exact compare_of_noValidPointer context memory h

end CertiLean.CompCert.V318.Concrete.Scalar

namespace CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

/-! ## The run of a body -/

/-- The temporaries `temps` with the pairs of `known` set in front: the first pair at an
identifier gives its value. -/
def overlay {model : ClightSemantics.Model} :
    List (Clight.Ident × model.Value) → TempEnvironment model → TempEnvironment model
  | [], temps => temps
  | (x, v) :: known, temps => (overlay known temps).set x v

/-- The value `known` gives a temporary is its value in `overlay known temps`. -/
theorem overlay_of_lookup {model : ClightSemantics.Model} {temps : TempEnvironment model}
    {x : Clight.Ident} {v : model.Value} :
    ∀ {known : List (Clight.Ident × model.Value)}, known.lookup x = some v →
      overlay known temps x = some v
  | (y, w) :: known, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      simp [overlay, TempEnvironment.set, h]
    · simp only [List.lookup, beq_false_of_ne hxy] at h
      simp only [overlay, TempEnvironment.set, hxy, ↓reduceIte]
      exact overlay_of_lookup h

/-- The value of a Clight expression of the forms of `evalExpr?` (constants, variables read
through `var`, temporaries read from `known`, unary and binary operations, casts), computed with
the scalar operations at `Scalar.noValidPointer composites` and the memory `()`; `none` on every
other form and wherever an operation is `none` there. -/
def evalAt (composites : CompositeEnvironment) (var : Clight.Ident → Clight.CType → Option Value)
    (known : List (Clight.Ident × Value)) : Clight.Expr → Option Value
  | .constInt bits _ => some (.int bits)
  | .constFloat bits _ => some (.float bits)
  | .constSingle bits _ => some (.single bits)
  | .constLong bits _ => some (.long bits)
  | .variable x type => var x type
  | .tempVariable x _ => known.lookup x
  | .unary operation value _ =>
    (evalAt composites var known value).bind fun v =>
      Scalar.unary (Scalar.noValidPointer composites) operation v value.typeOf ()
  | .binary operation left right _ =>
    match evalAt composites var known left, evalAt composites var known right with
    | some a, some b =>
      Scalar.binary (Scalar.noValidPointer composites) operation a left.typeOf b right.typeOf ()
    | _, _ => none
  | .cast value type =>
    (evalAt composites var known value).bind fun v =>
      Scalar.cast (Scalar.noValidPointer composites) v value.typeOf type ()
  | .dereference .. | .addressOf .. | .field .. | .sizeOf .. | .alignOf .. => none

/-- A `some` value of `evalAt` at the composite environment of `program` is the value of
`evalExpr?` at `clightModel program runtime`, in every memory, from every temporaries in which
`known` is overlaid. -/
theorem evalAt_sound {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    (temps : TempEnvironment (clightModel program runtime)) (memory : Memory.State) :
    ∀ {e : Clight.Expr} {v : Value}, evalAt program.composites var known e = some v →
      evalExpr? (clightModel program runtime) var (overlay known temps) memory e = some v := by
  intro e
  induction e with
  | constInt => intro v h; cases h; rfl
  | constFloat => intro v h; cases h; rfl
  | constSingle => intro v h; cases h; rfl
  | constLong => intro v h; cases h; rfl
  | «variable» x type => intro v h; exact h
  | tempVariable x type => intro v h; exact overlay_of_lookup h
  | unary operation value type ih =>
    intro v h
    simp only [evalAt, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hop⟩ := h
    simp only [evalExpr?, ih ha]
    exact Scalar.unary_of_noValidPointer (Memory.scalarContext program.composites) memory hop
  | binary operation left right type ihl ihr =>
    intro v h
    simp only [evalAt] at h
    split at h
    · next a b hl hr =>
      simp only [evalExpr?, ihl hl, ihr hr]
      exact Scalar.binary_of_noValidPointer (Memory.scalarContext program.composites) memory h
    · cases h
  | cast value type ih =>
    intro v h
    simp only [evalAt, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hcast⟩ := h
    simp only [evalExpr?, ih ha]
    exact Scalar.cast_of_noValidPointer (Memory.scalarContext program.composites) memory hcast
  | dereference | addressOf | field | sizeOf | alignOf => intro v h; cases h

/-- The values of the arguments `args` of a call, each cast to its formal type in `types`, as
`evalArgs?` computes them, with `evalAt` and the casts at `Scalar.noValidPointer composites`. -/
def evalArgsAt (composites : CompositeEnvironment)
    (var : Clight.Ident → Clight.CType → Option Value) (known : List (Clight.Ident × Value)) :
    List Clight.Expr → List Clight.CType → Option (List Value)
  | [], [] => some []
  | e :: es, t :: ts =>
    (evalAt composites var known e).bind fun v =>
      (Scalar.cast (Scalar.noValidPointer composites) v e.typeOf t ()).bind fun c =>
        (evalArgsAt composites var known es ts).map (c :: ·)
  | [], _ :: _ | _ :: _, [] => none

/-- A `some` list of `evalArgsAt` is the list of `evalArgs?`, in every memory, from every
temporaries in which `known` is overlaid. -/
theorem evalArgsAt_sound {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    (temps : TempEnvironment (clightModel program runtime)) (memory : Memory.State) :
    ∀ {args : List Clight.Expr} {types : List Clight.CType} {values : List Value},
      evalArgsAt program.composites var known args types = some values →
      evalArgs? (clightModel program runtime) var (overlay known temps) memory args types =
        some values
  | [], [], values, h => by cases h; rfl
  | e :: es, t :: ts, values, h => by
    simp only [evalArgsAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, c, hc, cs, hcs, rfl⟩ := h
    have hc' : (clightModel program runtime).cast v e.typeOf t memory = some c :=
      Scalar.cast_of_noValidPointer (Memory.scalarContext program.composites) memory hc
    simp only [evalArgs?, evalAt_sound temps memory hv, evalArgsAt_sound temps memory hcs]
    dsimp only [Option.bind]
    rw [hc']
    rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- Whether every value of `values` is canonical for the type of its parameter: its cast from that
type to itself at `Scalar.noValidPointer composites` is itself. -/
def castedCheck (composites : CompositeEnvironment) :
    List (Clight.Ident × Clight.CType) → List Value → Bool
  | parameter :: parameters, value :: values =>
    decide (Scalar.cast (Scalar.noValidPointer composites) value parameter.2 parameter.2 () =
        some value) &&
      castedCheck composites parameters values
  | _, _ => true

/-- `castedCheck` gives `ParametersCasted` at `clightModel program runtime`. -/
theorem casted_of_castedCheck {program : CheckedProgram} {runtime : Concrete.Runtime.Interface} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List Value},
      castedCheck program.composites parameters values = true →
        ParametersCasted (clightModel program runtime) parameters values
  | _ :: _, _ :: _, h => by
    simp only [castedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ParametersCasted]
    exact ⟨fun memory =>
      Scalar.cast_of_noValidPointer (Memory.scalarContext program.composites) memory h.1,
      casted_of_castedCheck h.2⟩
  | [], _, _ | _ :: _, [], _ => trivial

/-- Whether `function` is entered on `arguments` as `computes_of_callsReturn` requires: its
parameter and variable names are distinct, its parameter types are scalar (`scalarTypeBEq`),
there are as many arguments as parameters, and each is canonical for its type (`castedCheck`). -/
def entered (composites : CompositeEnvironment) (function : Clight.Function)
    (arguments : List Value) (accepts : Clight.CType → Bool := fun t => scalarTypeBEq t t) : Bool :=
  decide ((function.parameters ++ function.variables).map Prod.fst).Nodup &&
    function.parameters.all (fun parameter => accepts parameter.2) &&
    decide (function.parameters.length = arguments.length) &&
    castedCheck composites function.parameters arguments

/-- A function `entered` on `arguments` whose body `CallsReturn` `w` from every temporaries, with
the parameter reader and no pending statement, `Computes` `w` (`computes_of_callsReturn`). -/
theorem computes_of_entered {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List Value} {w : Value}
    (h : entered program.composites function arguments = true)
    (body : ∀ temps, CallsReturn program runtime function
      (parameterValue? function.parameters arguments) function.body [] temps w) :
    Computes program runtime function arguments w := by
  simp only [entered, Bool.and_eq_true] at h
  obtain ⟨⟨⟨nodup, byValue⟩, length⟩, casted⟩ := h
  exact computes_of_callsReturn (of_decide_eq_true nodup) (byValueType_of_all byValue)
    (of_decide_eq_true length) (casted_of_castedCheck casted) body

private def byValueParameter (type : Clight.CType) : Bool :=
  match accessMode type with
  | .byValue _ => true
  | .byReference | .byCopy | .byNothing => false

private theorem byValue_of_parameter {type : Clight.CType} (checked : byValueParameter type = true) :
    ByValueType type := by
  cases type <;> first | constructor | contradiction

/-- Keep the scalar reader for scalar frames. Other by-value frames read arguments at their
declared types, including object pointers. Neither reader dereferences a pointer. -/
@[no_expose] def nestedFrame? (composites : CompositeEnvironment) (function : Clight.Function)
    (arguments : List Value) : Option (Clight.Ident → Clight.CType → Option Value) :=
  if entered composites function arguments then some (parameterValue? function.parameters arguments)
  else if entered composites function arguments byValueParameter then
    some (declaredParameterValue? function.parameters arguments)
  else none

/-- At a function `entered` on `arguments` (scalar parameter types), `nestedFrame?` gives the scalar
reader `parameterValue?`. -/
theorem nestedFrame?_of_entered {composites function arguments}
    (checked : entered composites function arguments = true) :
    nestedFrame? composites function arguments = some (parameterValue? function.parameters arguments) := by
  simp only [nestedFrame?, checked, ite_true]

/-- A function whose frame `nestedFrame?` gives the reader `reader` on `arguments`, and whose body
`CallsReturn` `result` from every temporaries with that reader and no pending statement, `Computes`
`result`: by `computes_of_entered` at the scalar reader and by `computes_of_callsReturn_reader` at
the reader `declaredParameterValue?`. -/
theorem computes_of_nestedFrame {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List Value} {reader result}
    (frame : nestedFrame? program.composites function arguments = some reader)
    (body : ∀ temps, CallsReturn program runtime function reader function.body [] temps result) :
    Computes program runtime function arguments result := by
  unfold nestedFrame? at frame
  split at frame
  · next scalar => cases frame; exact computes_of_entered scalar body
  · split at frame
    · next checked =>
        cases frame
        simp only [entered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
        obtain ⟨⟨⟨distinct, byValue⟩, length⟩, casted⟩ := checked
        exact computes_of_callsReturn_reader distinct (fun param member => byValue_of_parameter (byValue param member))
          length (casted_of_castedCheck casted) (fun read => member_of_declaredParameterValue? read) body
    · cases frame

/-- The value that the statement `statement` of `function`, followed by the statements `pending`,
returns from the variables `var` and the temporaries `known`, with the operations at
`Scalar.noValidPointer composites` and the memory `()`, with recursion depth at most `fuel`
(every recursive call takes one unit; at a call `t = g(args)` the body of `g` and the rest of the
caller each get the remaining fuel, so the fuel bounds the depth, not the number of steps):
`skip` runs the next pending statement; `t = e`, `x = e` (at a scalar local variable `x` of its
own type), a sequence, a label and `if (c) a else b` run as in `CallsReturn`;
`switch (d) { cases }` evaluates `d`, takes its switch argument (`Scalar.switchArgument`) and
runs the statements from the case it selects (`selectSwitch`, `sequenceOfLabeledStatements`)
with no pending statement, as in `CallsReturn.switch`, so the selected case must return;
`t = g(args)` at a global `g` that is no parameter or variable of `function`, whose function
`lookup` gives at the type of its call, evaluates the arguments, checks its by-value frame with
`nestedFrame?` and runs its body from that reader and no temporary; `return e` gives the value of `e`
cast to the return type. `none` when the fuel runs out, at every other form (a `break` among
them), and wherever a value is `none`. -/
def runStmt (lookup : Clight.Ident → Option Clight.Function) (composites : CompositeEnvironment) :
    Nat → Clight.Function → (Clight.Ident → Clight.CType → Option Value) →
      List (Clight.Ident × Value) → Clight.Statement → List Clight.Statement → Option Value
  | 0, _, _, _, _, _ => none
  | fuel + 1, function, var, known, statement, pending =>
    match statement, pending with
    | .skip, next :: rest => runStmt lookup composites fuel function var known next rest
    | .setTemp x value, _ =>
      (evalAt composites var known value).bind fun u =>
        runStmt lookup composites fuel function var ((x, u) :: known) .skip pending
    | .call (some result) (.variable identifier type) args, _ =>
      match lookup identifier with
      | some callee =>
        if type = ClightSemantics.functionType callee ∧
            identifier ∉ (function.parameters ++ function.variables).map Prod.fst then
          (evalArgsAt composites var known args (callee.parameters.map Prod.snd)).bind
            fun values =>
              match nestedFrame? composites callee values with
              | some reader =>
                (runStmt lookup composites fuel callee reader
                    [] callee.body []).bind fun v =>
                  runStmt lookup composites fuel function var ((result, v) :: known) .skip pending
              | none => none
        else none
      | none => none
    | .sequence first second, _ =>
      runStmt lookup composites fuel function var known first (second :: pending)
    | .label _ body, _ => runStmt lookup composites fuel function var known body pending
    | .assign (.variable x t) value, _ =>
      if (x, t) ∈ function.parameters ++ function.variables ∧ scalarTypeBEq t t = true then
        (evalAt composites var known value).bind fun u =>
          (Scalar.cast (Scalar.noValidPointer composites) u value.typeOf t ()).bind fun v =>
            runStmt lookup composites fuel function (setVariable var x t v) known .skip pending
      else none
    | .ifThenElse condition thenBranch elseBranch, _ =>
      (evalAt composites var known condition).bind fun u =>
        (Scalar.boolValue (Scalar.noValidPointer composites) u condition.typeOf ()).bind
          fun decision =>
            runStmt lookup composites fuel function var known
              (if decision then thenBranch else elseBranch) pending
    | .switch discriminant cases, _ =>
      (evalAt composites var known discriminant).bind fun u =>
        (Scalar.switchArgument u discriminant.typeOf).bind fun argument =>
          runStmt lookup composites fuel function var known
            (sequenceOfLabeledStatements (selectSwitch argument cases)) []
    | .return (some value), _ =>
      (evalAt composites var known value).bind fun u =>
        Scalar.cast (Scalar.noValidPointer composites) u value.typeOf function.returnType ()
    | _, _ => none

/-- **Soundness of `runStmt` (every statement).** When every function `lookup` gives is an
internal definition of `program` at its identifier and the definition names of `program` are
distinct, a `some w` of `runStmt` at the composite environment of `program` is a derivation of
`CallsReturn` `w`, from every temporaries in which `known` is overlaid. -/
theorem runStmt_sound {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function}
    (lookup_mem : ∀ {identifier callee}, lookup identifier = some callee →
      (identifier, .function (.internal callee)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ {fuel : Nat} {function : Clight.Function}
      {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
      {statement : Clight.Statement} {pending : List Clight.Statement} {w : Value},
      runStmt lookup program.composites fuel function var known statement pending = some w →
      ∀ temps, CallsReturn program runtime function var statement pending (overlay known temps)
        w := by
  intro fuel
  induction fuel with
  | zero => intro function var known statement pending w h; simp [runStmt] at h
  | succ fuel ih =>
    intro function var known statement pending w h temps
    simp only [runStmt] at h
    split at h
    · exact .next (ih h temps)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact .setTemp (fun memory => evalAt_sound temps memory hu) (ih h temps)
    · split at h
      · next callee hl =>
        split at h
        · next hcheck =>
          obtain ⟨htype, habsent⟩ := hcheck
          subst htype
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨values, hargs, h⟩ := h
          split at h
          · next reader frame =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨v, hv, h⟩ := h
            exact .call ⟨namesNodup, lookup_mem hl, habsent⟩
              (fun memory => evalArgsAt_sound temps memory hargs)
              (computes_of_nestedFrame frame (fun calleeTemps => ih hv calleeTemps)) (ih h temps)
          · cases h
        · cases h
      · cases h
    · exact .sequence (ih h temps)
    · exact .label (ih h temps)
    · split at h
      · next hlocal =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, v, hv, h⟩ := h
        exact .assign hlocal.1 hlocal.2 (fun memory => evalAt_sound temps memory hu)
          (fun memory =>
            Scalar.cast_of_noValidPointer (Memory.scalarContext program.composites) memory hv)
          (ih h temps)
      · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, decision, hdecision, h⟩ := h
      exact .ifThenElse (fun memory => evalAt_sound temps memory hu)
        (fun memory => Scalar.boolValue_of_noValidPointer
          (Memory.scalarContext program.composites) memory hdecision)
        (ih h temps)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, argument, hargument, h⟩ := h
      exact .switch (fun memory => evalAt_sound temps memory hu) hargument (ih h temps)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hw⟩ := h
      exact .tail (execStmt?_return_of_cast (fun memory => evalAt_sound temps memory hu)
        (fun memory =>
          Scalar.cast_of_noValidPointer (Memory.scalarContext program.composites) memory hw))
    · cases h

/-- The value that `function` returns on `arguments`: it is `entered` on them, and `runStmt` runs
its body from its parameters (`parameterValue?`), no temporary and no pending statement. -/
def callRun (lookup : Clight.Ident → Option Clight.Function) (composites : CompositeEnvironment)
    (fuel : Nat) (function : Clight.Function) (arguments : List Value) : Option Value :=
  if entered composites function arguments then
    runStmt lookup composites fuel function (parameterValue? function.parameters arguments) []
      function.body []
  else none

/-- **Soundness of `callRun` (every function).** Under the premises of `runStmt_sound`, a
`some w` of `callRun` at the composite environment of `program` is a call that `Computes` `w`. -/
theorem callRun_sound {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function}
    (lookup_mem : ∀ {identifier callee}, lookup identifier = some callee →
      (identifier, .function (.internal callee)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {fuel : Nat} {function : Clight.Function} {arguments : List Value} {w : Value}
    (h : callRun lookup program.composites fuel function arguments = some w) :
    Computes program runtime function arguments w := by
  unfold callRun at h
  split at h
  · next hentered =>
    exact computes_of_entered hentered fun temps => runStmt_sound lookup_mem namesNodup h temps
  · cases h

/-! ## More fuel, and one returned value -/

/-- **More fuel gives the same run.** A `some w` of `runStmt` at the fuel `fuel` is its value at
every fuel `fuel' ≥ fuel`: the fuel only bounds the depth of the recursion. -/
theorem runStmt_mono {lookup : Clight.Ident → Option Clight.Function}
    {composites : CompositeEnvironment} :
    ∀ {fuel fuel' : Nat}, fuel ≤ fuel' →
      ∀ {function : Clight.Function} {var : Clight.Ident → Clight.CType → Option Value}
        {known : List (Clight.Ident × Value)} {statement : Clight.Statement}
        {pending : List Clight.Statement} {w : Value},
        runStmt lookup composites fuel function var known statement pending = some w →
          runStmt lookup composites fuel' function var known statement pending = some w := by
  intro fuel
  induction fuel with
  | zero => intro fuel' _ function var known statement pending w h; simp [runStmt] at h
  | succ fuel ih =>
    intro fuel' hle function var known statement pending w h
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      have hle : fuel ≤ fuel' := by omega
      simp only [runStmt] at h
      split at h
      · simp only [runStmt]; exact ih hle h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, h⟩ := h
        simp only [runStmt, hu, Option.bind_some]
        exact ih hle h
      · split at h
        · next callee hl =>
          split at h
          · next hcheck =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨values, hargs, h⟩ := h
            split at h
            · next reader frame =>
              simp only [Option.bind_eq_some_iff] at h
              obtain ⟨v, hv, h⟩ := h
              simp only [runStmt, hl, ite_eq_left hcheck, hargs, Option.bind_some, frame,
                ih hle hv]
              exact ih hle h
            · cases h
          · cases h
        · cases h
      · simp only [runStmt]; exact ih hle h
      · simp only [runStmt]; exact ih hle h
      · split at h
        · next hlocal =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨u, hu, v, hv, h⟩ := h
          simp only [runStmt]
          rw [ite_eq_left hlocal, hu, Option.bind_some, hv, Option.bind_some]
          exact ih hle h
        · cases h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, decision, hdecision, h⟩ := h
        simp only [runStmt, hu, Option.bind_some, hdecision]
        exact ih hle h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, argument, hargument, h⟩ := h
        simp only [runStmt, hu, Option.bind_some, hargument]
        exact ih hle h
      · simp only [runStmt]; exact h
      · cases h

/-- **More fuel gives the same value of `callRun`.** A `some w` of `callRun` at the fuel `fuel` is
its value at every fuel `fuel' ≥ fuel` (`runStmt_mono`). -/
theorem callRun_mono {lookup : Clight.Ident → Option Clight.Function}
    {composites : CompositeEnvironment} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {function : Clight.Function} {arguments : List Value} {w : Value}
    (h : callRun lookup composites fuel function arguments = some w) :
    callRun lookup composites fuel' function arguments = some w := by
  unfold callRun at h ⊢
  split at h
  · next hentered => rw [ite_eq_left hentered]; exact runStmt_mono hle h
  · cases h

/-- **A call returns one value.** When the functions of a set `S` call only functions of `S`
(`ClightSemantics.CallsClosed`) and `function` is one of them, a value `w` that the call of
`function` on the Clight values of `arguments` `Computes` is the Clight value of every `result`
it returns (`ReturnsAt`): from `stop` and the memory `Memory.empty` the two runs return to
`stop`, and a step of the concrete model from a state that calls no external function is
deterministic (`Laws.stepFunctional`, `ClightSemantics.ExternalCallsState.steps_returning_unique`).
-/
theorem eq_of_computes_of_returnsAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {S : Clight.Function → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.CallsClosed (clightModel program runtime)
      (Laws.Clight1FunctionEntry program runtime) S callee)
    {function : Clight.Function} (member : S function)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar} {w : Value}
    (computes : Computes program runtime function (arguments.map scalarValue) w)
    (returns : ReturnsAt program runtime function arguments result) : w = scalarValue result := by
  obtain ⟨_, _, run⟩ := computes Memory.empty
  obtain ⟨_, steps⟩ := run .stop
  obtain ⟨_, _, steps'⟩ := returns Memory.empty .stop
  exact (ClightSemantics.ExternalCallsState.steps_returning_unique
    (Laws.stepFunctional program runtime) closed.externalCallsClosed (fun h => False.elim h)
    (.internal (.calling member (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial)))
    steps steps').2.1

/-- The internal function that the definitions `definitions` give at `identifier`
(`List.lookup`), and `none` at the initializer of a module, an external function, a variable or no
definition. -/
def loweredFunction (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident) : Option Clight.Function :=
  match definitions.lookup identifier with
  | some (.function (.internal function)) =>
      if Program.isModuleInitializer function then none else some function
  | _ => none

/-- A function that `loweredFunction` gives at `identifier` is the internal function that the
definitions give there. -/
theorem lookup_of_loweredFunction {definitions : List (Clight.Ident × Clight.GlobDef)}
    {identifier : Clight.Ident} {function : Clight.Function}
    (h : loweredFunction definitions identifier = some function) :
    definitions.lookup identifier = some (.function (.internal function)) := by
  unfold loweredFunction at h
  split at h
  · next found =>
    split at h
    · cases h
    · cases h; exact found
  · cases h

/-- The program of an input has the functions that `loweredFunction` gives. -/
theorem loweredFunction_mem {input : Closing.Input} {identifier : Clight.Ident}
    {function : Clight.Function}
    (found : loweredFunction input.evaluation.lowered.definitions identifier = some function) :
    (identifier, .function (.internal function)) ∈ input.program.input.definitions := by
  refine input.lowered_function_mem (lookup_of_loweredFunction found) ?_
  unfold loweredFunction at found
  split at found
  · split at found
    · cases found
    · next ordinary => cases found; exact Bool.eq_false_iff.mpr ordinary
  · cases found

/-! ## The check -/

/-- **The check of the entry run of a function with calls, at a pipeline input.** The lowered
definitions of `input` define its function (`memberCheck`), `entry` names no definition of its
program, the Clight parameter types are those of `arguments`, `callRun` over the internal
functions of the lowered file (`loweredFunction`) at the composite environment of the program
gives the Clight value of `result` on the Clight values of `arguments` with recursion depth at
most `fuel` (`runStmt`: the fuel bounds the depth, not the number of steps), and the cast of
`result` from the return type to `int` is `word` (`wordCheck`). -/
noncomputable def inputCheckAt (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (fuel : Nat) (input : Closing.Input) :
    Bool :=
  memberCheck input &&
    decide (entry ∉ input.program.input.definitions.map Prod.fst) &&
    decide (input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    decide (callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites fuel input.function (arguments.map scalarValue) =
        some (scalarValue result)) &&
    wordCheck input.function result word

/-- **Soundness of the check at a pipeline input (every input).** If `inputCheckAt` holds, every
checked program whose input is the program input of `input` with the entry
`callEntry input.identifier temp input.function arguments` appended as `main`
(`zeroParameterProgram`) runs at every runtime interface from every initial state by the Clight
steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`RunsToFinal`). No premise but the check. -/
theorem inputCheckAt_sound {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {fuel : Nat} {input : Closing.Input}
    (checked : inputCheckAt entry arguments result word fuel input = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input.program.input entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  simp only [inputCheckAt, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨member, fresh⟩, parameterTypes⟩, ran⟩, wordChecked⟩ := checked
  intro program programInput runtime
  have namesNodup := Program.Certificate.definitionNamesNodup input.programCertificate
  have computes : Computes input.program runtime input.function (arguments.map scalarValue)
      (scalarValue result) :=
    callRun_sound loweredFunction_mem namesNodup (of_decide_eq_true ran)
  cases CheckedProgram.eq_of_input (right := entryProgram input.program entry
    (callEntry input.identifier temp input.function arguments)) programInput
  exact entryProgram_runs_atCalls_of_cast (ReturnsAt.of_computes computes).atCalls
    (input.function_mem (of_decide_eq_true member)) namesNodup (of_decide_eq_true fresh)
    (of_decide_eq_true parameterTypes) (of_wordCheck wordChecked _)

/-- The certificate of the check, plain data with no proof: the recording of the module, whether
the closure is inlined (`Config.lp64With inlineClosure`), whether the input is `filtered`, the
position `index` of the function in the evaluation's definitions (as in
`EntryCheck.Certificate`), and the fuel of the run (a bound on the recursion depth of
`runStmt`). -/
structure Certificate extends EntryCheck.Selection where
  /-- The fuel of `callRun`: the bound on the recursion depth of `runStmt` (at a call the callee
  and the rest of the caller each get the remaining fuel), not on the number of steps. -/
  fuel : Nat

/-- **The check of the entry run of a function with calls.** The pipeline evaluates on the
recording of the certificate and its checks pass (`Selection.input?`), `inputCheckAt` holds at
that input, and `input`, `callee` and `function` are its program input, identifier and function.
-/
noncomputable def check (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : Certificate) : Bool :=
  match certificate.input? with
  | some closingInput =>
      inputCheckAt entry arguments result word certificate.fuel closingInput &&
        decide (input = closingInput.program.input) &&
        decide (callee = closingInput.identifier) &&
        decide (function = closingInput.function)
  | none => false

/-- **Soundness of the check (every certificate).** If `check` holds, then every checked program
whose input is `input` with the entry `callEntry callee temp function arguments` appended as
`main` (`zeroParameterProgram`) runs at every runtime interface from every initial state by the
Clight steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`RunsToFinal` at the entry with these fields), the statement of `EntryCheck.check_sound`. No
premise but the check, whose
certificate is data. -/
theorem check_sound {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    (checked : check input callee entry function arguments result word certificate = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  unfold check at checked
  split at checked
  next closingInput _ =>
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨⟨checked, inputEq⟩, calleeEq⟩, functionEq⟩ := checked
    cases of_decide_eq_true inputEq
    cases of_decide_eq_true calleeEq
    cases of_decide_eq_true functionEq
    exact inputCheckAt_sound checked
  next => cases checked

/-! ## From an `EntryCheck` certificate -/

/-- The certificate of `Calls.check` with the recording, the flags and the index of an
`EntryCheck` certificate and the fuel `fuel`. -/
def _root_.CertiLean.EndToEnd.EntryCheck.Certificate.toCalls
    (certificate : EntryCheck.Certificate) (fuel : Nat) : Calls.Certificate :=
  ⟨certificate.toSelection, fuel⟩

/-- The pipeline input of `certificate.toCalls fuel` is that of `certificate`. -/
theorem toCalls_input? (certificate : EntryCheck.Certificate) (fuel : Nat) :
    (certificate.toCalls fuel).input? = certificate.input? :=
  rfl

/-- **`EntryCheck.check` and the run give `check`.** When `EntryCheck.check` holds at a
certificate whose pipeline input is `closingInput`, and `callRun` with the fuel `fuel` gives the
Clight value of `result` on the Clight values of `arguments` at `closingInput`, `check` holds at
the same fields and `certificate.toCalls fuel`. -/
theorem check_of_entryCheck {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    {closingInput : Closing.Input} {fuel : Nat}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (ran : callRun (loweredFunction closingInput.evaluation.lowered.definitions)
      closingInput.program.composites fuel closingInput.function (arguments.map scalarValue) =
        some (scalarValue result)) :
    check input callee entry function arguments result word (certificate.toCalls fuel) = true := by
  obtain ⟨_, member, fresh, parameterTypes, wordChecked, rfl, rfl, rfl⟩ :=
    EntryCheck.of_check computed checked
  unfold check
  rw [toCalls_input?, computed]
  simp only [inputCheckAt, Bool.and_eq_true, member, wordChecked, EntryCheck.Certificate.toCalls,
    ran, decide_eq_true_eq, fresh, parameterTypes, not_false_eq_true, and_self]

/-- **One value at a call-free body, from the return.** When the call of the function of a
pipeline input on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`) and the body of the function has no `call` and no `builtin`
(`Clight.Statement.callFree`), every value `w` that `callRun` gives at the input on the Clight
values of `arguments`, at every fuel, is the Clight value of `result`: at the runtime interface
`Runtime.Interface.empty` the call `Computes` `w` (`callRun_sound`), and the function alone is
closed under calls (`ClightSemantics.CallsClosed.of_callFree`, `eq_of_computes_of_returnsAt`). -/
theorem eq_of_callRun_of_returns {input : Closing.Input}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {fuel : Nat} {w : Value} (returns : Returns input.program input.function arguments result)
    (callFree : input.function.body.callFree = true)
    (ran : callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites fuel input.function (arguments.map scalarValue) = some w) :
    w = scalarValue result :=
  eq_of_computes_of_returnsAt (ClightSemantics.CallsClosed.of_callFree callFree) rfl
    (callRun_sound (runtime := Runtime.Interface.empty)
      loweredFunction_mem (Program.Certificate.definitionNamesNodup input.programCertificate) ran)
    (returns_iff_forall_returnsAt.1 returns Runtime.Interface.empty)

/-- **One value at a call-free body, from `EntryCheck.check`.** When `EntryCheck.check` holds at a
certificate whose pipeline input is `closingInput` and the body of the function of `closingInput`
is call-free (`Clight.Statement.callFree`), every value `w` that `callRun` gives at `closingInput`
on the Clight values of `arguments`, at every fuel, is the Clight value of `result`
(`eq_of_callRun_of_returns` at the return that `EntryCheck.of_check` gives, at either route of the
certificate). -/
theorem eq_of_callRun_of_entryCheck {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    {closingInput : Closing.Input} {fuel : Nat} {w : Value}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (callFree : closingInput.function.body.callFree = true)
    (ran : callRun (loweredFunction closingInput.evaluation.lowered.definitions)
      closingInput.program.composites fuel closingInput.function (arguments.map scalarValue) =
        some w) :
    w = scalarValue result :=
  eq_of_callRun_of_returns (EntryCheck.of_check computed checked).1 callFree ran

/-- **`EntryCheck.check` and a run of `callRun` give `check` at a call-free body.** When
`EntryCheck.check` holds at a certificate whose pipeline input is `closingInput`, the body of the
function of `closingInput` is call-free (`Clight.Statement.callFree`), and `callRun` with the fuel
`fuel` gives some value at `closingInput` on the Clight values of `arguments`, `check` holds at
the same fields and `certificate.toCalls fuel`: the value is the Clight value of `result`
(`eq_of_callRun_of_entryCheck`, `check_of_entryCheck`). -/
theorem check_of_entryCheck_of_callFree {input : Clight.ProgramInput}
    {callee entry : Clight.Ident} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.Certificate} {closingInput : Closing.Input}
    {fuel : Nat}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (callFree : closingInput.function.body.callFree = true)
    (ran : (callRun (loweredFunction closingInput.evaluation.lowered.definitions)
      closingInput.program.composites fuel closingInput.function
        (arguments.map scalarValue)).isSome = true) :
    check input callee entry function arguments result word (certificate.toCalls fuel) = true := by
  obtain ⟨w, ran⟩ := Option.isSome_iff_exists.1 ran
  cases eq_of_callRun_of_entryCheck computed checked callFree ran
  exact check_of_entryCheck computed checked ran

end CertiLean.EndToEnd.EntryCheck.Calls

namespace CertiLean.CompCert.V318.Concrete.Scalar

/-! ## Operations on values that are no pointer

At a value that is no pointer the operations (`cast`, `boolValue`, `unary`, `binary`) do not
test a pointer, so their value at a context and a memory is their value at
`noValidPointer context.composites` and `()`, and they give no pointer. -/

section NonPointer


/-- Whether a value is no pointer. -/
def nonPointer : Value → Bool
  | .pointer .. => false
  | _ => true

/-- `nonPointer` is `false` at a pointer. -/
@[simp] theorem nonPointer_pointer (block : Block) (offset : Offset) :
    nonPointer (.pointer block offset) = false := rfl
/-- The undefined value is no pointer. -/
@[simp] theorem nonPointer_undefined : nonPointer .undefined = true := rfl
/-- An `int` value is no pointer. -/
@[simp] theorem nonPointer_int (bits : UInt32) : nonPointer (.int bits) = true := rfl
/-- A `long` value is no pointer. -/
@[simp] theorem nonPointer_long (bits : UInt64) : nonPointer (.long bits) = true := rfl
/-- A `float` value is no pointer. -/
@[simp] theorem nonPointer_float (bits : UInt64) : nonPointer (.float bits) = true := rfl
/-- A `single` value is no pointer. -/
@[simp] theorem nonPointer_single (bits : UInt32) : nonPointer (.single bits) = true := rfl
/-- The value of a Boolean (`valueOfBool`) is no pointer. -/
@[simp] theorem nonPointer_valueOfBool (truth : Bool) : nonPointer (valueOfBool truth) = true := by
  cases truth <;> rfl

variable {Memory : Type} (context : Context Memory) (memory : Memory)

/-- At a value that is no pointer, `cast` at `context` and `memory` is `cast` at
`noValidPointer context.composites` and `()`. -/
theorem cast_eq_noValidPointer {value : Value} (hv : nonPointer value = true)
    (source target : Clight.CType) :
    cast context value source target memory =
      cast (noValidPointer context.composites) value source target () := by
  unfold cast
  generalize classifyCast source target = c
  cases c <;> cases value <;> simp_all

/-- A `cast` of a value that is no pointer is no pointer. -/
theorem nonPointer_of_cast {value result : Value} {source target : Clight.CType}
    (hv : nonPointer value = true) (h : cast context value source target memory = some result) :
    nonPointer result = true := by
  unfold cast at h
  generalize classifyCast source target = c at h
  cases c <;> cases value <;> (try simp_all [Option.map_eq_some_iff]) <;>
    (try split at h) <;> (try obtain ⟨_, _, rfl⟩ := h) <;> (try simp_all)

/-- At a value that is no pointer, `boolValue` at `context` and `memory` is `boolValue` at
`noValidPointer context.composites` and `()`. -/
theorem boolValue_eq_noValidPointer {value : Value} (hv : nonPointer value = true)
    (type : Clight.CType) :
    boolValue context value type memory =
      boolValue (noValidPointer context.composites) value type () := by
  unfold boolValue
  generalize classifyBool type = c
  cases c <;> cases value <;> simp_all

/-- A `some` result of `boolValue` mapped through a function `f` whose values are no pointer is no
pointer. -/
theorem nonPointer_of_boolValue_map {value : Value} {type : Clight.CType} {result : Value}
    {f : Bool → Value} (hf : ∀ b, nonPointer (f b) = true)
    (h : (boolValue context value type memory).map f = some result) : nonPointer result = true := by
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hf b

/-- At a value that is no pointer, `unary` at `context` and `memory` is `unary` at
`noValidPointer context.composites` and `()`. -/
theorem unary_eq_noValidPointer {value : Value} (hv : nonPointer value = true)
    (operation : Clight.UnaryOperation) (type : Clight.CType) :
    unary context operation value type memory =
      unary (noValidPointer context.composites) operation value type () := by
  cases operation <;> simp only [unary, notBool, boolValue_eq_noValidPointer context memory hv]

/-- A `unary` value is no pointer. -/
theorem nonPointer_of_unary {value result : Value} {operation : Clight.UnaryOperation}
    {type : Clight.CType} (h : unary context operation value type memory = some result) :
    nonPointer result = true := by
  cases operation
  · exact nonPointer_of_boolValue_map context memory (fun _ => nonPointer_valueOfBool _) h
  all_goals
    simp only [unary, notInt, negative, absFloat] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;> rfl

/-- At values that are no pointer, `binaryArithmetic` at `context` and `memory` is
`binaryArithmetic` at `noValidPointer context.composites` and `()`. -/
theorem binaryArithmetic_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (operation : Clight.BinaryOperation)
    (leftType rightType : Clight.CType) :
    binaryArithmetic context operation left leftType right rightType memory =
      binaryArithmetic (noValidPointer context.composites) operation left leftType right
        rightType () := by
  unfold binaryArithmetic
  simp only [cast_eq_noValidPointer context memory hl, cast_eq_noValidPointer context memory hr]

/-- The integer operations give no pointer when the width's value constructor gives none. -/
theorem nonPointer_of_evaluateWord {W : Type} {width : Nat} [FixedWord W width] {wrap : W → Value}
    (scalar : ∀ bits, nonPointer (wrap bits) = true) {operation : Clight.BinaryOperation}
    {signedness : Clight.Signedness} {left right : W} {result : Value}
    (h : evaluateWord wrap operation signedness left right = some result) :
    nonPointer result = true := by
  cases operation <;> simp only [evaluateWord, Option.map_eq_some_iff, Option.some.injEq] at h <;>
    (try obtain ⟨_, _, rfl⟩ := h) <;> (try subst h) <;> simp_all

/-- The float operations give no pointer when the format's value constructor gives none. -/
theorem nonPointer_of_evaluateFloat {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]
    [AndOp Word] [OrOp Word] [XorOp Word] [DecidableEq Word] [OfNat Word 0]
    {wrap : Word → Value} (scalar : ∀ bits, nonPointer (wrap bits) = true)
    {operation : Clight.BinaryOperation} {left right : Word} {result : Value}
    (h : evaluateFloat wrap operation left right = some result) :
    nonPointer result = true := by
  cases operation <;>
    simp only [evaluateFloat, Option.map_eq_some_iff, Option.some.injEq] at h <;>
    (try obtain ⟨_, _, rfl⟩ := h) <;> (try subst h) <;> simp_all

/-- A `binaryArithmetic` value is no pointer. -/
theorem nonPointer_of_binaryArithmetic {operation : Clight.BinaryOperation} {left right : Value}
    {leftType rightType : Clight.CType} {result : Value}
    (h : binaryArithmetic context operation left leftType right rightType memory = some result) :
    nonPointer result = true := by
  unfold binaryArithmetic at h
  dsimp only at h
  split at h
  · split at h
    · exact nonPointer_of_evaluateWord (wrap := Value.int) (fun _ => rfl) h
    · exact nonPointer_of_evaluateWord (wrap := Value.long) (fun _ => rfl) h
    · exact nonPointer_of_evaluateFloat (wrap := Value.float) (fun _ => rfl) h
    · exact nonPointer_of_evaluateFloat (wrap := Value.single) (fun _ => rfl) h
    · cases h
  · cases h

/-- At values that are no pointer, `pointerCompare` at `context` and `memory` is `pointerCompare` at
`noValidPointer context.composites` and `()`. -/
theorem pointerCompare_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (comparison : Comparison) :
    pointerCompare context memory comparison left right =
      pointerCompare (noValidPointer context.composites) () comparison left right := by
  cases left <;> cases right <;> simp_all [pointerCompare]

/-- At values that are no pointer, `add` at `context` and `memory` is `add` at
`noValidPointer context.composites` and `()`. -/
theorem add_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (leftType rightType : Clight.CType) :
    add context left leftType right rightType memory =
      add (noValidPointer context.composites) left leftType right rightType () := by
  unfold add
  split
  · cases left <;> cases right <;> simp_all [addPointerInt, Context.sizeOf, noValidPointer]
  · cases left <;> cases right <;> simp_all [addPointerLong, Context.sizeOf, noValidPointer]
  · cases left <;> cases right <;> simp_all [addPointerInt, Context.sizeOf, noValidPointer]
  · cases left <;> cases right <;> simp_all [addPointerLong, Context.sizeOf, noValidPointer]
  · exact binaryArithmetic_eq_noValidPointer context memory hl hr _ _ _

/-- An `add` of values that are no pointer is no pointer. -/
theorem nonPointer_of_add {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) {leftType rightType : Clight.CType} {result : Value}
    (h : add context left leftType right rightType memory = some result) :
    nonPointer result = true := by
  unfold add at h
  split at h
  any_goals exact nonPointer_of_binaryArithmetic context memory h
  all_goals
    cases left <;> cases right <;> simp_all [addPointerInt, addPointerLong] <;> subst h <;> rfl

/-- At values that are no pointer, `subtract` at `context` and `memory` is `subtract` at
`noValidPointer context.composites` and `()`. -/
theorem subtract_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (leftType rightType : Clight.CType) :
    subtract context left leftType right rightType memory =
      subtract (noValidPointer context.composites) left leftType right rightType () := by
  unfold subtract
  split
  · cases left <;> cases right <;> simp_all [subtractPointerInt, Context.sizeOf, noValidPointer]
  · cases left <;> cases right <;> simp_all [subtractPointers]
  · cases left <;> cases right <;> simp_all [subtractPointerLong, Context.sizeOf, noValidPointer]
  · exact binaryArithmetic_eq_noValidPointer context memory hl hr _ _ _

/-- A `subtract` of values that are no pointer is no pointer. -/
theorem nonPointer_of_subtract {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) {leftType rightType : Clight.CType} {result : Value}
    (h : subtract context left leftType right rightType memory = some result) :
    nonPointer result = true := by
  unfold subtract at h
  split at h
  any_goals exact nonPointer_of_binaryArithmetic context memory h
  all_goals
    cases left <;> cases right <;> simp_all [subtractPointerInt, subtractPointerLong,
      subtractPointers] <;> subst h <;> rfl

/-- At values that are no pointer, `compare` at `context` and `memory` is `compare` at
`noValidPointer context.composites` and `()`. -/
theorem compare_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (comparison : Comparison) (leftType rightType : Clight.CType) :
    compare context comparison left leftType right rightType memory =
      compare (noValidPointer context.composites) comparison left leftType right rightType () := by
  unfold compare
  dsimp only
  split
  · rw [pointerCompare_eq_noValidPointer context memory hl hr]
  · cases right <;> simp only [] <;>
      rw [pointerCompare_eq_noValidPointer context memory hl rfl]
  · cases left <;> simp only [] <;>
      rw [pointerCompare_eq_noValidPointer context memory rfl hr]
  · cases right <;> simp_all [pointerCompare_eq_noValidPointer context memory hl hr]
  · cases left <;> simp_all [pointerCompare_eq_noValidPointer context memory hl hr]
  · exact binaryArithmetic_eq_noValidPointer context memory hl hr _ _ _

/-- A `compare` value is no pointer. -/
theorem nonPointer_of_compare {comparison : Comparison} {left right : Value}
    {leftType rightType : Clight.CType} {result : Value}
    (h : compare context comparison left leftType right rightType memory = some result) :
    nonPointer result = true := by
  unfold compare at h
  dsimp only at h
  split at h
  any_goals exact nonPointer_of_binaryArithmetic context memory h
  all_goals
    (try split at h) <;>
    first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact nonPointer_valueOfBool _)
      | cases h

/-- At values that are no pointer, `binary` at `context` and `memory` is `binary` at
`noValidPointer context.composites` and `()`. -/
theorem binary_eq_noValidPointer {left right : Value} (hl : nonPointer left = true)
    (hr : nonPointer right = true) (operation : Clight.BinaryOperation)
    (leftType rightType : Clight.CType) :
    binary context operation left leftType right rightType memory =
      binary (noValidPointer context.composites) operation left leftType right rightType () := by
  cases operation <;> simp only [binary, comparisonOfOperation]
  · exact add_eq_noValidPointer context memory hl hr _ _
  · exact subtract_eq_noValidPointer context memory hl hr _ _
  all_goals first
    | exact binaryArithmetic_eq_noValidPointer context memory hl hr _ _ _
    | rfl
    | exact compare_eq_noValidPointer context memory hl hr _ _ _

/-- A `binary` value of values that are no pointer is no pointer. -/
theorem nonPointer_of_binary {operation : Clight.BinaryOperation} {left right : Value}
    (hl : nonPointer left = true) (hr : nonPointer right = true)
    {leftType rightType : Clight.CType} {result : Value}
    (h : binary context operation left leftType right rightType memory = some result) :
    nonPointer result = true := by
  cases operation <;> simp only [binary, comparisonOfOperation] at h
  · exact nonPointer_of_add context memory hl hr h
  · exact nonPointer_of_subtract context memory hl hr h
  all_goals first
    | exact nonPointer_of_binaryArithmetic context memory h
    | exact nonPointer_of_compare context memory h
    | (unfold shift at h; dsimp only at h; split at h <;>
        first
          | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)
          | cases h)

end NonPointer

end CertiLean.CompCert.V318.Concrete.Scalar

namespace CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

/-! ## The fuel bound at a call-free body -/

mutual
/-- The size of a statement that bounds the recursion depth of `runStmt` at a call-free
statement: `1` at a leaf, `2` at `t = e` and `x = e` (each runs the pending `skip`), and one more
than the sizes of the parts at a sequence, a label, `if`, a loop and a `switch`. -/
def statementSize : Clight.Statement → Nat
  | .setTemp .. | .assign .. => 2
  | .sequence first second => statementSize first + statementSize second + 1
  | .ifThenElse _ thenBranch elseBranch => statementSize thenBranch + statementSize elseBranch + 1
  | .loop body increment => statementSize body + statementSize increment + 1
  | .switch _ cases => labeledSize cases + 1
  | .label _ body => statementSize body + 1
  | _ => 1

/-- The size of labeled statements: one more than the sizes of the arms and the tail, and `1` at
the end, the size of the `skip` that ends `sequenceOfLabeledStatements`. -/
def labeledSize : Clight.LabeledStatements → Nat
  | .nil => 1
  | .cons _ statement tail => statementSize statement + labeledSize tail + 1
end

/-- The size of the statements from a case to the end is the size of their labeled statements. -/
theorem statementSize_sequenceOfLabeledStatements :
    ∀ cases : Clight.LabeledStatements,
      statementSize (sequenceOfLabeledStatements cases) = labeledSize cases
  | .nil => by simp [sequenceOfLabeledStatements, statementSize, labeledSize]
  | .cons _ statement tail => by
    simp [sequenceOfLabeledStatements, statementSize, labeledSize,
      statementSize_sequenceOfLabeledStatements tail]

/-- The labeled statements that `selectSwitchDefault` selects (from the `default` label, `.nil` when
there is no `default`) are no larger (`labeledSize`) than the labeled statements. -/
theorem labeledSize_selectSwitchDefault :
    ∀ cases : Clight.LabeledStatements, labeledSize (selectSwitchDefault cases) ≤ labeledSize cases
  | .nil => by simp [selectSwitchDefault]
  | .cons none _ _ => by simp [selectSwitchDefault]
  | .cons (some _) statement tail => by
    simp only [selectSwitchDefault, labeledSize]
    have := labeledSize_selectSwitchDefault tail
    omega

/-- The labeled statements from the case that `selectSwitchCase value` selects are no larger than
the labeled statements. -/
theorem labeledSize_selectSwitchCase {value : Int} :
    ∀ {cases selected : Clight.LabeledStatements}, selectSwitchCase value cases = some selected →
      labeledSize selected ≤ labeledSize cases
  | .nil, _, h => by cases h
  | .cons none statement tail, _, h => by
    simp only [selectSwitchCase] at h
    have := labeledSize_selectSwitchCase h
    simp only [labeledSize]
    omega
  | .cons (some candidate) statement tail, _, h => by
    simp only [selectSwitchCase] at h
    split at h
    · cases h; exact Nat.le_refl _
    · have := labeledSize_selectSwitchCase h
      simp only [labeledSize]
      omega

/-- The statements that a `switch` selects are no larger than its labeled statements. -/
theorem labeledSize_selectSwitch (value : Int) (cases : Clight.LabeledStatements) :
    labeledSize (selectSwitch value cases) ≤ labeledSize cases := by
  unfold selectSwitch
  split
  · next selected h => exact labeledSize_selectSwitchCase h
  · exact labeledSize_selectSwitchDefault cases

/-- The size of a statement followed by pending statements: the bound on the recursion depth of
`runStmt` there. -/
def runSize (statement : Clight.Statement) (pending : List Clight.Statement) : Nat :=
  statementSize statement + (pending.map statementSize).sum

/-- **The fuel bound (every call-free statement).** At a statement with no `call` and no `builtin`
followed by pending statements with none, a `some w` of `runStmt` at any fuel is its value at
every fuel at least `runSize statement pending`: each recursive call of `runStmt` there lowers
`runSize` by at least one. -/
theorem runStmt_of_runSize_le {lookup : Clight.Ident → Option Clight.Function}
    {composites : CompositeEnvironment} :
    ∀ {fuel fuel' : Nat} {function : Clight.Function}
      {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
      {statement : Clight.Statement} {pending : List Clight.Statement} {w : Value},
      statement.callFree = true → pending.all Clight.Statement.callFree = true →
      runSize statement pending ≤ fuel' →
      runStmt lookup composites fuel function var known statement pending = some w →
        runStmt lookup composites fuel' function var known statement pending = some w := by
  intro fuel
  induction fuel with
  | zero => intro fuel' function var known statement pending w _ _ _ h; simp [runStmt] at h
  | succ fuel ih =>
    intro fuel' function var known statement pending w hfree hpending hle h
    have hpos : 1 ≤ statementSize statement := by
      cases statement <;> simp [statementSize]
    cases fuel' with
    | zero => simp only [runSize] at hle; omega
    | succ fuel' =>
      simp only [runStmt] at h
      split at h
      · next next rest =>
        simp only [List.all_cons, Bool.and_eq_true] at hpending
        simp only [runSize, statementSize, List.map_cons, List.sum_cons] at hle
        simp only [runStmt]
        exact ih hpending.1 hpending.2 (by simp only [runSize]; omega) h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, h⟩ := h
        simp only [runSize, statementSize] at hle
        simp only [runStmt, hu, Option.bind_some]
        exact ih rfl hpending (by simp only [runSize, statementSize]; omega) h
      · simp [Clight.Statement.callFree] at hfree
      · next first second =>
        simp only [Clight.Statement.callFree, Bool.and_eq_true] at hfree
        simp only [runSize, statementSize] at hle
        simp only [runStmt]
        exact ih hfree.1 (by simp [hfree.2, hpending])
          (by simp only [runSize, List.map_cons, List.sum_cons]; omega) h
      · next body =>
        simp only [Clight.Statement.callFree] at hfree
        simp only [runSize, statementSize] at hle
        simp only [runStmt]
        exact ih hfree hpending (by simp only [runSize]; omega) h
      · split at h
        · next hlocal =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨u, hu, v, hv, h⟩ := h
          simp only [runSize, statementSize] at hle
          simp only [runStmt]
          rw [ite_eq_left hlocal, hu, Option.bind_some, hv, Option.bind_some]
          exact ih rfl hpending (by simp only [runSize, statementSize]; omega) h
        · cases h
      · next condition thenBranch elseBranch =>
        simp only [Clight.Statement.callFree, Bool.and_eq_true] at hfree
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, decision, hdecision, h⟩ := h
        simp only [runSize, statementSize] at hle
        simp only [runStmt, hu, Option.bind_some, hdecision]
        refine ih (by cases decision <;> simp [hfree.1, hfree.2]) hpending ?_ h
        cases decision <;> simp only [runSize, Bool.false_eq_true, ↓reduceIte] <;> omega
      · next discriminant cases =>
        simp only [Clight.Statement.callFree] at hfree
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨u, hu, argument, hargument, h⟩ := h
        simp only [runSize, statementSize] at hle
        simp only [runStmt, hu, Option.bind_some, hargument]
        refine ih (sequenceOfLabeledStatements_callFree (selectSwitch_callFree hfree)) rfl ?_ h
        have := labeledSize_selectSwitch argument cases
        simp only [runSize, statementSize_sequenceOfLabeledStatements, List.map_nil,
          List.sum_nil]
        omega
      · simp only [runStmt]; exact h
      · cases h


/-! ## Progress at a call-free body -/

section Progress

open CertiLean.CompCert.V318.Concrete.Laws

/-- Whether the expression `e` is of the forms of `evalAt` and reads only the temporaries of
`assigned` and the variables (with their types) of `variables`. -/
def readsAssigned (assigned : List Clight.Ident) (variables : List (Clight.Ident × Clight.CType)) :
    Clight.Expr → Bool
  | .constInt .. | .constFloat .. | .constSingle .. | .constLong .. => true
  | .variable x type => decide ((x, type) ∈ variables)
  | .tempVariable x _ => decide (x ∈ assigned)
  | .unary _ value _ => readsAssigned assigned variables value
  | .binary _ left right _ =>
    readsAssigned assigned variables left && readsAssigned assigned variables right
  | .cast value _ => readsAssigned assigned variables value
  | .dereference .. | .addressOf .. | .field .. | .sizeOf .. | .alignOf .. => false

/-- Whether the labeled statements have a `default` label. -/
def hasDefault : Clight.LabeledStatements → Bool
  | .nil => false
  | .cons none _ _ => true
  | .cons (some _) _ tail => hasDefault tail

/-- Whether `check` holds at the statements from every label of `cases` to the end
(`sequenceOfLabeledStatements`). -/
def casesCheck (check : Clight.Statement → Bool) : Clight.LabeledStatements → Bool
  | .nil => true
  | .cons label statement tail =>
    check (sequenceOfLabeledStatements (.cons label statement tail)) && casesCheck check tail

/-- When `casesCheck check` holds at `cases`, the statements from the case that
`selectSwitchCase value` selects pass `check`. -/
theorem casesCheck_selectSwitchCase {check : Clight.Statement → Bool} {value : Int} :
    ∀ {cases selected : Clight.LabeledStatements}, casesCheck check cases = true →
      selectSwitchCase value cases = some selected →
        check (sequenceOfLabeledStatements selected) = true
  | .nil, _, _, h => by cases h
  | .cons none statement tail, _, hcheck, h => by
    simp only [casesCheck, Bool.and_eq_true] at hcheck
    simp only [selectSwitchCase] at h
    exact casesCheck_selectSwitchCase hcheck.2 h
  | .cons (some candidate) statement tail, _, hcheck, h => by
    simp only [casesCheck, Bool.and_eq_true] at hcheck
    simp only [selectSwitchCase] at h
    split at h
    · cases h; exact hcheck.1
    · exact casesCheck_selectSwitchCase hcheck.2 h

/-- When `casesCheck check` holds at `cases` and `cases` has a `default` label, the statements from
that label (`selectSwitchDefault`) pass `check`. -/
theorem casesCheck_selectSwitchDefault {check : Clight.Statement → Bool} :
    ∀ {cases : Clight.LabeledStatements}, casesCheck check cases = true →
      hasDefault cases = true →
        check (sequenceOfLabeledStatements (selectSwitchDefault cases)) = true
  | .nil, _, h => by cases h
  | .cons none statement tail, hcheck, _ => by
    simp only [casesCheck, Bool.and_eq_true] at hcheck
    exact hcheck.1
  | .cons (some candidate) statement tail, hcheck, h => by
    simp only [casesCheck, Bool.and_eq_true] at hcheck
    simp only [hasDefault] at h
    simp only [selectSwitchDefault]
    exact casesCheck_selectSwitchDefault hcheck.2 h

/-- The statements a `switch` with a `default` label selects pass every check that the
statements from each of its labels pass. -/
theorem casesCheck_selectSwitch {check : Clight.Statement → Bool}
    {cases : Clight.LabeledStatements} (hcheck : casesCheck check cases = true)
    (hdefault : hasDefault cases = true) (value : Int) :
    check (sequenceOfLabeledStatements (selectSwitch value cases)) = true := by
  unfold selectSwitch
  split
  · next selected h => exact casesCheck_selectSwitchCase hcheck h
  · exact casesCheck_selectSwitchDefault hcheck hdefault

/-- **The flow check.** Whether the statement `statement` of `function`, followed by the
statements `pending`, runs in `runStmt` wherever its Clight run returns, when the temporaries of
`assigned` and the variables of `variables` hold values, with recursion depth at most `fuel`:
each form is one that `runStmt` runs, each expression reads only temporaries and variables that
hold values on every path to it (`readsAssigned`), every path ends at a `return e`, and a `switch`
has a `default` label and the statements from each of its labels pass with no pending statement,
so the selected case returns. A `call`, a `builtin`, a loop, a `break`, a `continue`, a `goto`, a
`return` with no value and a `skip` with no pending statement fail. -/
def flowCheck (function : Clight.Function) :
    Nat → List Clight.Ident → List (Clight.Ident × Clight.CType) → Clight.Statement →
      List Clight.Statement → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, assigned, variables, statement, pending =>
    match statement, pending with
    | .skip, next :: rest => flowCheck function fuel assigned variables next rest
    | .setTemp x value, _ =>
      readsAssigned assigned variables value &&
        flowCheck function fuel (x :: assigned) variables .skip pending
    | .sequence first second, _ =>
      flowCheck function fuel assigned variables first (second :: pending)
    | .label _ body, _ => flowCheck function fuel assigned variables body pending
    | .assign (.variable x t) value, _ =>
      decide ((x, t) ∈ function.parameters ++ function.variables) && scalarTypeBEq t t &&
        readsAssigned assigned variables value &&
        flowCheck function fuel assigned
          ((x, t) :: variables.filter fun p => decide (p.1 ≠ x)) .skip pending
    | .ifThenElse condition thenBranch elseBranch, _ =>
      readsAssigned assigned variables condition &&
        flowCheck function fuel assigned variables thenBranch pending &&
        flowCheck function fuel assigned variables elseBranch pending
    | .switch discriminant cases, _ =>
      readsAssigned assigned variables discriminant && hasDefault cases &&
        casesCheck (fun statement => flowCheck function fuel assigned variables statement [])
          cases
    | .return (some value), _ => readsAssigned assigned variables value
    | _, _ => false

/-- **`evalAt` gives every value of an expression that reads assigned names.** When `var` reads
only values of `EvalExpr`, holds a value at every variable of `variables` and no pointer, and
`known` holds no pointer and the values of `temps` at the temporaries of `assigned`, a value `v`
of an expression that `readsAssigned` in `EvalExpr` is its value in `evalAt`, and no pointer:
the operations at a value that is no pointer do not test a pointer
(`Scalar.cast_eq_noValidPointer`, ...). -/
theorem evalAt_of_evalExpr {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
    {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)}
    (hvar : ∀ x t u, var x t = some u →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x t) u)
    (variablesSome : ∀ p ∈ variables, (var p.1 p.2).isSome = true)
    (varNonPointer : ∀ x t u, var x t = some u → Scalar.nonPointer u = true)
    (assignedKnown : ∀ x ∈ assigned, ∃ v, known.lookup x = some v ∧ temps x = some v)
    (knownNonPointer : ∀ p ∈ known, Scalar.nonPointer p.2 = true) :
    ∀ {e : Clight.Expr} {v : (clightModel program runtime).Value},
      readsAssigned assigned variables e = true →
        EvalExpr (clightModel program runtime) locals temps memory e v →
        evalAt program.composites var known e = some v ∧ Scalar.nonPointer v = true := by
  intro e
  induction e with
  | constInt => intro v _ h; cases h with
    | constInt => exact ⟨rfl, rfl⟩
    | lvalue l _ => cases l
  | constFloat => intro v _ h; cases h with
    | constFloat => exact ⟨rfl, rfl⟩
    | lvalue l _ => cases l
  | constSingle => intro v _ h; cases h with
    | constSingle => exact ⟨rfl, rfl⟩
    | lvalue l _ => cases l
  | constLong => intro v _ h; cases h with
    | constLong => exact ⟨rfl, rfl⟩
    | lvalue l _ => cases l
  | «variable» x type =>
    intro v hreads h
    simp only [readsAssigned, decide_eq_true_eq] at hreads
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (variablesSome _ hreads)
    have same := EvalExpr.unique
      (Laws.stepFunctional program runtime).toEvalFunctional (hvar x type u hu) h
    subst same
    exact ⟨hu, varNonPointer x type _ hu⟩
  | tempVariable x type =>
    intro v hreads h
    simp only [readsAssigned, decide_eq_true_eq] at hreads
    obtain ⟨w, hk, ht⟩ := assignedKnown x hreads
    cases h with
    | temp hl =>
      rw [ht] at hl
      cases hl
      exact ⟨hk, knownNonPointer _ (mem_of_lookup hk)⟩
    | lvalue l _ => cases l
  | unary operation value type ih =>
    intro v hreads h
    simp only [readsAssigned] at hreads
    cases h with
    | unary hvalue hoperation =>
      obtain ⟨he, hnp⟩ := ih hreads hvalue
      have hop := (Scalar.unary_eq_noValidPointer (Memory.scalarContext program.composites) memory
        hnp _ _).symm.trans hoperation
      simp only [evalAt, he]
      exact ⟨hop, Scalar.nonPointer_of_unary _ _ hoperation⟩
    | lvalue l _ => cases l
  | binary operation left right type ihl ihr =>
    intro v hreads h
    simp only [readsAssigned, Bool.and_eq_true] at hreads
    cases h with
    | binary hleft hright hoperation =>
      obtain ⟨hl, hlnp⟩ := ihl hreads.1 hleft
      obtain ⟨hr, hrnp⟩ := ihr hreads.2 hright
      have hop := (Scalar.binary_eq_noValidPointer (Memory.scalarContext program.composites) memory
        hlnp hrnp _ _ _).symm.trans hoperation
      simp only [evalAt, hl, hr]
      exact ⟨hop, Scalar.nonPointer_of_binary _ _ hlnp hrnp hoperation⟩
    | lvalue l _ => cases l
  | cast value type ih =>
    intro v hreads h
    simp only [readsAssigned] at hreads
    cases h with
    | cast hvalue hcast =>
      obtain ⟨he, hnp⟩ := ih hreads hvalue
      have hop := (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites) memory
        hnp _ _).symm.trans hcast
      simp only [evalAt, he]
      exact ⟨hop, Scalar.nonPointer_of_cast _ _ hnp hcast⟩
    | lvalue l _ => cases l
  | dereference | addressOf | field | sizeOf | alignOf => intro v hreads _; cases hreads

/-- `x.bind f = some w` when `x = some a` and `f a = some w`. -/
theorem bind_eq_some_of {α β : Type} {x : Option α} {f : α → Option β} {a : α} {w : β}
    (hx : x = some a) (hf : f a = some w) : x.bind f = some w := by
  subst hx; exact hf

/-- The temporaries after `x = v`, read at an assigned temporary. -/
theorem assignedKnown_set {temps : TempEnvironment (clightModel program runtime)}
    {known : List (Clight.Ident × Value)} {assigned : List Clight.Ident}
    (assignedKnown : ∀ x ∈ assigned, ∃ v, known.lookup x = some v ∧ temps x = some v)
    (x : Clight.Ident) (v : Value) :
    ∀ y ∈ x :: assigned, ∃ w, ((x, v) :: known).lookup y = some w ∧
      (temps.set x v) y = some w := by
  intro y member
  by_cases hyx : y = x
  · subst hyx
    exact ⟨v, by simp [List.lookup], ite_eq_left rfl⟩
  · obtain ⟨w, hk, ht⟩ := assignedKnown y (List.mem_of_ne_of_mem hyx member)
    refine ⟨w, ?_, ?_⟩
    · simp only [List.lookup, beq_false_of_ne hyx]; exact hk
    · simp only [TempEnvironment.set, hyx, ↓reduceIte]; exact ht

/-- **Progress (every call-free run that returns).** In a frame of `function` entered by the
Clight1 entry, let a Clight run from the state of `statement`, followed by `pending` and any
continuation `base`, reach a state that runs no statement (`target`). When `flowCheck` holds
there, `var` reads the frame memory (`FrameMemory`), holds a value at each variable of
`variables` and no pointer, and `known` holds no pointer and the values of `temps` at the
temporaries of `assigned`, `runStmt` gives a value at some fuel: each step of the run is a step
of `runStmt`, whose evaluations give the values of the run (`evalAt_of_evalExpr`), and the run
reaches a `return e` before it leaves the statements of `flowCheck`. -/
theorem runStmt_of_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {start target : ClightSemantics.State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace}
    (steps : Steps (clightModel program runtime) (Clight1FunctionEntry program runtime) start
      traces target)
    (stopped : ∀ {f s k l t m}, target ≠ .executing f s k l t m) :
    ∀ {fuel : Nat} {statement : Clight.Statement} {pending : List Clight.Statement}
      {base : Continuation (clightModel program runtime)}
      {var : Clight.Ident → Clight.CType → Option Value} {known : List (Clight.Ident × Value)}
      {temps : TempEnvironment (clightModel program runtime)} {memory : Memory.State}
      {assigned : List Clight.Ident} {variables : List (Clight.Ident × Clight.CType)},
      start = .executing function statement (pendingContinuation pending base) locals temps
        memory →
      flowCheck function fuel assigned variables statement pending = true →
      FrameMemory program runtime locals initialMemory memory var →
      (∀ p ∈ variables, (var p.1 p.2).isSome = true) →
      (∀ x t u, var x t = some u → Scalar.nonPointer u = true) →
      (∀ x ∈ assigned, ∃ v, known.lookup x = some v ∧ temps x = some v) →
      (∀ p ∈ known, Scalar.nonPointer p.2 = true) →
      ∃ n w, runStmt lookup program.composites n function var known statement pending =
        some w := by
  induction steps with
  | refl =>
    intro _ _ _ _ _ _ _ _ _ _ hstart
    exact absurd hstart stopped
  | @cons source trace middle traces target hstep htail ih =>
    intro fuel statement pending base var known temps memory assigned variables hstart hflow
      frame variablesSome varNonPointer assignedKnown knownNonPointer
    subst hstart
    have evaluated := fun {e : Clight.Expr} {v : (clightModel program runtime).Value} =>
      @evalAt_of_evalExpr program runtime var known locals temps memory assigned variables
        (frame.evalVar temps) variablesSome varNonPointer assignedKnown knownNonPointer e v
    cases fuel with
    | zero => simp [flowCheck] at hflow
    | succ fuel =>
    cases statement with
    | skip =>
      cases pending with
      | nil => simp [flowCheck] at hflow
      | cons next rest =>
        simp only [flowCheck] at hflow
        simp only [pendingContinuation] at hstep
        cases hstep with
        | skipSequence =>
          obtain ⟨n, w, h⟩ := ih stopped rfl hflow frame variablesSome varNonPointer
            assignedKnown knownNonPointer
          exact ⟨n + 1, w, by simp only [runStmt]; exact h⟩
        | skipCall hcall => simp [Continuation.IsCall] at hcall
    | setTemp x value =>
      simp only [flowCheck, Bool.and_eq_true] at hflow
      obtain ⟨hreads, hflow⟩ := hflow
      cases hstep with
      | setTemp heval =>
        obtain ⟨hv, hnp⟩ := evaluated hreads heval
        obtain ⟨n, w, h⟩ := ih stopped rfl hflow frame variablesSome varNonPointer
          (assignedKnown_set assignedKnown x _) (by
            intro p member
            rcases List.mem_cons.1 member with rfl | member
            · exact hnp
            · exact knownNonPointer p member)
        exact ⟨n + 1, w, by simp only [runStmt]; exact bind_eq_some_of hv h⟩
    | assign left value =>
      cases left
      case «variable» x t =>
        simp only [flowCheck, Bool.and_eq_true, decide_eq_true_eq] at hflow
        obtain ⟨⟨⟨hmember, hscalar⟩, hreads⟩, hflow⟩ := hflow
        cases hstep with
        | assign hlvalue hrvalue hcast hassign =>
          obtain ⟨block, hlocal⟩ := FunctionEntry1.localLookup entry hmember
          cases hlvalue with
          | «local» hl =>
            rw [hlocal] at hl
            cases hl
            obtain ⟨hv, hnp⟩ := evaluated hreads hrvalue
            have hcast' := (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites)
              memory hnp _ _).symm.trans hcast
            have byValueT := byValueType_of_scalarTypeBEq hscalar
            have casted := (byValueAssignment program runtime).castedAfterCast hcast
            obtain ⟨n, w, h⟩ := ih stopped rfl hflow
              (frame.assign entry hlocal byValueT casted hassign)
              (by
                intro p member
                rcases List.mem_cons.1 member with rfl | member
                · simp [setVariable, hscalar]; rfl
                · obtain ⟨member, hne⟩ := List.mem_filter.1 member
                  simp only [decide_eq_true_eq] at hne
                  simp only [setVariable, hne, ↓reduceIte]
                  exact variablesSome p member)
              (by
                intro y s u hu
                simp only [setVariable] at hu
                by_cases hyx : y = x
                · simp only [hyx, ↓reduceIte] at hu
                  by_cases hts : scalarTypeBEq t s = true
                  · simp only [hts, ↓reduceIte] at hu
                    obtain rfl := Option.some.inj hu
                    exact Scalar.nonPointer_of_cast (Memory.scalarContext program.composites)
                      memory hnp hcast
                  · simp only [hts, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at hu
                · simp only [hyx, ↓reduceIte] at hu
                  exact varNonPointer y s u hu)
              assignedKnown knownNonPointer
            refine ⟨n + 1, w, ?_⟩
            simp only [runStmt, hmember, hscalar, and_self, ↓reduceIte]
            exact bind_eq_some_of hv (bind_eq_some_of hcast' h)
          | «global» hl _ =>
            rw [hlocal] at hl
            cases hl
      all_goals simp [flowCheck] at hflow
    | call | builtin | loop | «break» | «continue» | goto => simp [flowCheck] at hflow
    | «return» value =>
      cases value with
      | none => simp [flowCheck] at hflow
      | some value =>
        simp only [flowCheck] at hflow
        cases hstep with
        | returnSome heval hcast _ =>
          obtain ⟨hv, hnp⟩ := evaluated hflow heval
          have hcast' := (Scalar.cast_eq_noValidPointer (Memory.scalarContext program.composites)
            memory hnp _ _).symm.trans hcast
          exact ⟨1, _, by simp only [runStmt]; exact bind_eq_some_of hv hcast'⟩
    | sequence first second =>
      simp only [flowCheck] at hflow
      cases hstep with
      | sequence =>
        obtain ⟨n, w, h⟩ := ih (pending := second :: pending) stopped rfl hflow frame
          variablesSome varNonPointer assignedKnown knownNonPointer
        exact ⟨n + 1, w, by simp only [runStmt]; exact h⟩
    | label name body =>
      simp only [flowCheck] at hflow
      cases hstep with
      | label =>
        obtain ⟨n, w, h⟩ := ih stopped rfl hflow frame variablesSome varNonPointer
          assignedKnown knownNonPointer
        exact ⟨n + 1, w, by simp only [runStmt]; exact h⟩
    | ifThenElse condition thenBranch elseBranch =>
      simp only [flowCheck, Bool.and_eq_true] at hflow
      obtain ⟨⟨hreads, hthen⟩, helse⟩ := hflow
      cases hstep with
      | ifThenElse heval hbool =>
        obtain ⟨hv, hnp⟩ := evaluated hreads heval
        have hbool' := (Scalar.boolValue_eq_noValidPointer
          (Memory.scalarContext program.composites) memory hnp _).symm.trans hbool
        obtain ⟨n, w, h⟩ := ih (fuel := fuel) stopped rfl (by split <;> assumption) frame
          variablesSome varNonPointer assignedKnown knownNonPointer
        exact ⟨n + 1, w, by
          simp only [runStmt]; exact bind_eq_some_of hv (bind_eq_some_of hbool' h)⟩
    | switch discriminant cases =>
      simp only [flowCheck, Bool.and_eq_true] at hflow
      obtain ⟨⟨hreads, hdefault⟩, hcases⟩ := hflow
      cases hstep with
      | switch heval hargument =>
        rename_i argument
        obtain ⟨hv, _⟩ := evaluated hreads heval
        obtain ⟨n, w, h⟩ := ih (pending := []) (base := .switch (pendingContinuation pending base))
          stopped rfl (casesCheck_selectSwitch hcases hdefault argument) frame variablesSome
          varNonPointer assignedKnown knownNonPointer
        exact ⟨n + 1, w, by
          simp only [runStmt]; exact bind_eq_some_of hv (bind_eq_some_of hargument h)⟩

/-- The Clight value of a scalar is no pointer. -/
theorem nonPointer_scalarValue (scalar : CertiLean.Runtime.Scalar) :
    Scalar.nonPointer (scalarValue scalar) = true := by
  cases scalar <;> rfl

/-- A value that `parameterValue?` reads is one of the arguments. -/
theorem mem_of_parameterValue? {V : Type} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List V}
      {x : Clight.Ident} {t : Clight.CType} {v : V},
      parameterValue? parameters values x t = some v → v ∈ values
  | (y, u) :: parameters, w :: values, x, t, v, h => by
    simp only [parameterValue?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_self ..
      · cases h
    · exact List.mem_cons_of_mem _ (mem_of_parameterValue? h)
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [parameterValue?] at h

/-- `parameterValue?` reads a value at each parameter when the parameter names are distinct,
the parameter types are scalar (`scalarTypeBEq`) and there are as many values as parameters. -/
theorem parameterValue?_isSome {V : Type} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List V},
      (parameters.map Prod.fst).Nodup →
      parameters.all (fun parameter => scalarTypeBEq parameter.2 parameter.2) = true →
      parameters.length = values.length →
      ∀ p ∈ parameters, (parameterValue? parameters values p.1 p.2).isSome = true
  | (y, u) :: parameters, w :: values, nodup, scalar, length, p, member => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    simp only [List.all_cons, Bool.and_eq_true] at scalar
    rcases List.mem_cons.1 member with rfl | member
    · simp [parameterValue?, scalar.1]
    · have hne : p.1 ≠ y := by
        intro h
        apply nodup.1
        rw [← h]
        exact List.mem_map_of_mem member
      simp only [parameterValue?, hne, ↓reduceIte]
      exact parameterValue?_isSome nodup.2 scalar.2 (by simpa using length) p member
  | [], _, _, _, _, _, member => by cases member
  | _ :: _, [], _, _, length, _, _ => by simp at length

/-- **`callRun` gives a value at a run that returns (progress).** When `function` is `entered` on
the Clight values of `arguments`, `flowCheck` holds at its body from its parameters, and the call
of `function` on the Clight values of `arguments` returns the Clight value of `result`
(`ReturnsAt`), `callRun` gives a value at some fuel: the run from `stop` and `Memory.empty` enters
the body by the Clight1 entry, whose frame `parameterValue?` reads (as in
`computes_of_callsReturn`), and `runStmt_of_steps` follows it to its `return`. -/
theorem callRun_of_returnsAt {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {lookup : Clight.Ident → Option Clight.Function} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {fuel : Nat}
    (hentered : entered program.composites function (arguments.map scalarValue) = true)
    (flowed : flowCheck function fuel [] function.parameters function.body [] = true)
    (returns : ReturnsAt program runtime function arguments result) :
    ∃ n w, callRun lookup program.composites n function (arguments.map scalarValue) =
      some w := by
  have parts := hentered
  simp only [entered, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨nodup, scalar⟩, length⟩, castedChecked⟩ := parts
  have nodup := of_decide_eq_true nodup
  have length := of_decide_eq_true length
  have casted := casted_of_castedCheck (runtime := runtime) castedChecked
  have parametersNodup : (function.parameters.map Prod.fst).Nodup := by
    rw [List.map_append] at nodup
    exact (List.nodup_append.1 nodup).1
  obtain ⟨traces, finalMemory, steps⟩ := returns Memory.empty .stop
  cases steps with
  | cons hstep htail =>
    cases hstep with
    | internalFunction entry =>
      replace entry : ClightSemantics.FunctionEntry1 (clightModel program runtime)
          (allocator program runtime) function (arguments.map scalarValue) Memory.empty _ _ _ :=
        entry
      have frame : FrameMemory program runtime _ Memory.empty _
          (parameterValue? function.parameters (arguments.map scalarValue)) := {
        allocated := Memory.functionEntry_localAllocationInvariant program runtime entry
        preserves := Memory.functionEntry_preservesExistingBlocks program runtime entry
        reads := by
          intro x t u h
          obtain ⟨member, byValueT⟩ := member_of_parameterValue? h
          obtain ⟨block, found, dereference⟩ :=
            entry.parameterDereference (assignmentSeparation program runtime)
              ((functionEntryLocalBlocksInjective program runtime) entry) member
              ((byValueAssignment program runtime).byValueReadback byValueT
                (castedValue_of_parameterValue? casted h))
          exact ⟨block, found, dereference⟩ }
      obtain ⟨n, w, h⟩ := runStmt_of_steps (lookup := lookup) entry htail
        (fun h => by cases h) (fuel := fuel) (statement := function.body) (pending := [])
        (base := .stop) (known := []) (assigned := []) rfl flowed frame
        (parameterValue?_isSome parametersNodup scalar length)
        (fun x t u hu => by
          obtain ⟨s, _, rfl⟩ := List.mem_map.1 (mem_of_parameterValue? hu)
          exact nonPointer_scalarValue s)
        (fun _ member => by cases member) (fun _ member => by cases member)
      exact ⟨n, w, by unfold callRun; rw [ite_eq_left hentered]; exact h⟩

end Progress

/-! ## The fuel from the certificate: the `callRun` premise discharged at call-free bodies

**Progress and the fuel.** At a call-free body the run of `callRun` is a theorem,
not a premise. `progressCheck closingInput arguments` is a computation on the certificate: the
body is call-free, the function is `entered` on the Clight values of `arguments`, and `flowCheck`
holds at the body from the parameters with the fuel `statementSize` of the body (every statement
the run can reach is of the forms that `runStmt` runs, every temporary and variable it reads is
set before, and every `switch` has a `default`). With `EntryCheck.check` at `c` it gives `callRun`
at the fuel `statementSize` of the body, with the Clight value of `result`
(`callRun_of_fragment`), and `check` at `c.toCalls c.fragmentFuel` from `c.progressCheck`
(`check_of_check`), so the statement of `EntryCheck.check_sound` with that second premise is a
corollary of `check_sound` (`check_sound_of_entryCheck`). The call returns `result`
(`Closing.Input.returns`);
each step of that Clight run from a statement that `flowCheck` accepts is a step of `runStmt`
(`runStmt_of_steps`: at a value that is no pointer the operations do not depend on the context
and the memory, `Scalar.cast_eq_noValidPointer` and the rest, and `evalAt` gives the value of
every expression it reads, `evalAt_of_evalExpr`), so `callRun` gives a value at some fuel
(`callRun_of_returnsAt`); at a call-free statement a value at a fuel is the value at every fuel
of at least the size of the statements still to run (`runStmt_of_runSize_le`). Bodies with calls
are not covered. -/

/-- **The progress check of a pipeline input.** The body of the function of `input` has no
`call` and no `builtin` (`Clight.Statement.callFree`), the function is `entered` on the Clight
values of `arguments` at the composite environment of the program, and `flowCheck` holds at its
body from its parameters with the fuel `statementSize` of the body: every statement the run can
reach is of the forms that `runStmt` runs, every temporary and variable it reads is set before,
and every `switch` has a `default`. A computation on the certificate, no run. -/
noncomputable def progressCheck (input : Closing.Input)
    (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  input.function.body.callFree &&
    entered input.program.composites input.function (arguments.map scalarValue) &&
    flowCheck input.function (statementSize input.function.body) [] input.function.parameters
      input.function.body []

/-- **The run at the fuel of the body, from the return.** When the call of the function of a
pipeline input on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`) and `progressCheck` holds at the input, `callRun` with the fuel `statementSize` of the
body gives the Clight value of `result` on the Clight values of `arguments`: `callRun` gives a
value at some fuel (`callRun_of_returnsAt`), at the fuel of the body too
(`runStmt_of_runSize_le`), and that value is the Clight value of `result`
(`eq_of_callRun_of_returns`). -/
theorem callRun_of_returns {input : Closing.Input} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar}
    (returns : Returns input.program input.function arguments result)
    (progressed : progressCheck input arguments = true) :
    callRun (loweredFunction input.evaluation.lowered.definitions) input.program.composites
      (statementSize input.function.body) input.function (arguments.map scalarValue) =
        some (scalarValue result) := by
  simp only [progressCheck, Bool.and_eq_true] at progressed
  obtain ⟨⟨callFree, hentered⟩, flowed⟩ := progressed
  obtain ⟨n, w, ran⟩ := callRun_of_returnsAt
    (lookup := loweredFunction input.evaluation.lowered.definitions) hentered flowed
    (returns_iff_forall_returnsAt.1 returns Runtime.Interface.empty)
  unfold callRun at ran
  rw [ite_eq_left hentered] at ran
  have bounded : callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites (statementSize input.function.body) input.function
        (arguments.map scalarValue) = some w := by
    unfold callRun
    rw [ite_eq_left hentered]
    exact runStmt_of_runSize_le callFree rfl (by simp [runSize]) ran
  rw [bounded, eq_of_callRun_of_returns returns callFree bounded]

/-- **The run at the fuel of the body, from `EntryCheck.check` (`callRun` at a fragment).** When
`EntryCheck.check` holds at a certificate whose pipeline input is `closingInput` and
`progressCheck` holds at `closingInput`, `callRun` with the fuel `statementSize` of the body of the
function of `closingInput` gives the Clight value of `result` on the Clight values of `arguments`
(`callRun_of_returns` at the return that `EntryCheck.of_check` gives). -/
theorem callRun_of_fragment {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    {closingInput : Closing.Input}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (progressed : progressCheck closingInput arguments = true) :
    callRun (loweredFunction closingInput.evaluation.lowered.definitions)
      closingInput.program.composites (statementSize closingInput.function.body)
      closingInput.function (arguments.map scalarValue) = some (scalarValue result) :=
  callRun_of_returns (EntryCheck.of_check computed checked).1 progressed

/-- The fuel of an `EntryCheck` certificate: `statementSize` of the body of the function of its
pipeline input, and `0` when the pipeline does not evaluate on its recording. -/
noncomputable def _root_.CertiLean.EndToEnd.EntryCheck.Certificate.fragmentFuel
    (certificate : EntryCheck.Certificate) : Nat :=
  match certificate.input? with
  | some input => statementSize input.function.body
  | none => 0

/-- `progressCheck` at the pipeline input of an `EntryCheck` certificate, and `false` when the
pipeline does not evaluate on its recording: a computation on the certificate. -/
noncomputable def _root_.CertiLean.EndToEnd.EntryCheck.Certificate.progressCheck
    (certificate : EntryCheck.Certificate) (arguments : List CertiLean.Runtime.Scalar) : Bool :=
  match certificate.input? with
  | some input => Calls.progressCheck input arguments
  | none => false

/-- **`EntryCheck.check` gives `check`, no run assumed.** When `EntryCheck.check` holds at a
certificate `c` and its progress check holds (`c.progressCheck arguments`: a call-free body of the
forms `runStmt` runs, a computation on the certificate), `check` holds at the same fields and
`c.toCalls c.fragmentFuel`: the `callRun` premise of `check_of_entryCheck` is
`callRun_of_fragment`. -/
theorem check_of_check {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (progressed : certificate.progressCheck arguments = true) :
    check input callee entry function arguments result word
      (certificate.toCalls certificate.fragmentFuel) = true := by
  cases computed : certificate.input? with
  | none =>
    simp only [EntryCheck.Certificate.progressCheck, computed, Bool.false_eq_true] at progressed
  | some closingInput =>
    simp only [EntryCheck.Certificate.progressCheck, computed] at progressed
    simp only [EntryCheck.Certificate.fragmentFuel, computed]
    exact check_of_entryCheck computed checked (callRun_of_fragment computed checked progressed)

/-- **The fragment soundness through the calls form.** The statement of `EntryCheck.check_sound`
with the progress check of the certificate as a second premise: if `EntryCheck.check` and
`certificate.progressCheck arguments` hold, every checked program whose input is `input` with the
entry `callEntry callee temp function arguments` appended as `main` runs at every runtime
interface from every initial state to a final state with result `word`; the proof is
`check_sound` at `check_of_check`. -/
theorem check_sound_of_entryCheck {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : EntryCheck.Certificate}
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (progressed : certificate.progressCheck arguments = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  check_sound (check_of_check checked progressed)

section Closed

open CertiLean.Source.Claim (calleesOf callsClosedCheck calledCallee CalledExternals
  DefinedFunctions externalCallsClosed_of_callsClosedCheck)

/-! ## One value at a body with calls

The closure check `closedCheck` and the closure `callClosure` it checks are in
`EndToEnd/EntryCheck.lean`, where the module route (`EntryCheck.moduleCheck`) decides them too. -/

/-- **A call returns one value, at a body with calls.** When `closedCheck` holds at a pipeline
input, a value `w` that the call of its function on the Clight values of `arguments` `Computes`
is the Clight value of every `result` it returns (`ReturnsAt`): the function is one of the
closure (`DefinedFunctions`), which is closed under calls with no external function
(`externalCallsClosed_of_closedCheck`, `not_calledExternals_of_closedCheck`), and the two runs
from `stop` and `Memory.empty` return to `stop`
(`ClightSemantics.ExternalCallsState.steps_returning_unique` with `Laws.stepFunctional`). -/
theorem eq_of_computes_of_closedCheck {input : Closing.Input}
    {runtime : Concrete.Runtime.Interface} (closed : closedCheck input = true)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {w : Value} (computes : Computes input.program runtime input.function
      (arguments.map scalarValue) w)
    (returns : ReturnsAt input.program runtime input.function arguments result) :
    w = scalarValue result := by
  obtain ⟨_, _, run⟩ := computes Memory.empty
  obtain ⟨_, steps⟩ := run .stop
  obtain ⟨_, _, steps'⟩ := returns Memory.empty .stop
  have parts := closed
  simp only [closedCheck, Bool.and_eq_true] at parts
  have member : DefinedFunctions input.program (callClosure input.program input.identifier)
      input.function :=
    ⟨input.identifier, by simpa using parts.1.1.1, of_decide_eq_true parts.1.1.2⟩
  exact (ClightSemantics.ExternalCallsState.steps_returning_unique
    (Laws.stepFunctional input.program runtime) (externalCallsClosed_of_closedCheck closed)
    (fun h => absurd h (not_calledExternals_of_closedCheck closed))
    (.internal (.calling member (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial)))
    steps steps').2.1

/-- **One value at a body with calls, from the return.** When the call of the function of a
pipeline input on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`) and `closedCheck` holds at the input, every value `w` that `callRun` gives at the
input on the Clight values of `arguments`, at every fuel, is the Clight value of `result`: at
`Runtime.Interface.empty` the call `Computes` `w` (`callRun_sound`), and
`eq_of_computes_of_closedCheck`. The call-free case is `eq_of_callRun_of_returns`. -/
theorem eq_of_callRun_of_closedCheck {input : Closing.Input}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {fuel : Nat} {w : Value} (returns : Returns input.program input.function arguments result)
    (closed : closedCheck input = true)
    (ran : callRun (loweredFunction input.evaluation.lowered.definitions)
      input.program.composites fuel input.function (arguments.map scalarValue) = some w) :
    w = scalarValue result :=
  eq_of_computes_of_closedCheck closed
    (callRun_sound (runtime := Runtime.Interface.empty)
      loweredFunction_mem (Program.Certificate.definitionNamesNodup input.programCertificate) ran)
    (returns_iff_forall_returnsAt.1 returns Runtime.Interface.empty)

/-- **`EntryCheck.check`, the closure check and a run of `callRun` give `check`.** When
`EntryCheck.check` holds at a certificate whose pipeline input is `closingInput`, `closedCheck`
holds at `closingInput` and `callRun` with the fuel `fuel` gives some value at `closingInput` on
the Clight values of `arguments`, `check` holds at the same fields and `certificate.toCalls fuel`:
the value is the Clight value of `result` (`eq_of_callRun_of_closedCheck` at the return that
`EntryCheck.of_check` gives, at either route of the certificate; `check_of_entryCheck`).
The body may call the internal functions of the closure; the run giving some value is a premise,
which `check_of_entryCheck_of_progressCheckCalls` (`EntryCheck/CallSteps.lean`) discharges. -/
theorem check_of_entryCheck_of_closedCheck {input : Clight.ProgramInput}
    {callee entry : Clight.Ident} {function : Clight.Function}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.Certificate} {closingInput : Closing.Input}
    {fuel : Nat}
    (computed : certificate.input? = some closingInput)
    (checked : EntryCheck.check input callee entry function arguments result word certificate =
      true)
    (closed : closedCheck closingInput = true)
    (ran : (callRun (loweredFunction closingInput.evaluation.lowered.definitions)
      closingInput.program.composites fuel closingInput.function
        (arguments.map scalarValue)).isSome = true) :
    check input callee entry function arguments result word (certificate.toCalls fuel) = true := by
  obtain ⟨w, ran⟩ := Option.isSome_iff_exists.1 ran
  cases eq_of_callRun_of_closedCheck (EntryCheck.of_check computed checked).1 closed ran
  exact check_of_entryCheck computed checked ran

end Closed

end CertiLean.EndToEnd.EntryCheck.Calls
