/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Concrete

/-!
# Bodies that call internal functions

`computes_of_execStmt?` covers a body without calls whose variables are only read. This module
covers the bodies `EmitC` generates: labelled, left-nested sequences that assign scalar local
variables in memory, branch on conditions, and call internal functions of the program into
temporaries, `t = g(args); x = t; ...`, at the concrete model `clightModel program runtime` with
the Clight1 entry.

* `evalArgs? model var temps memory args types`: the values of the arguments `args` of a call,
  each cast to its formal type in `types` (`EvalExprList`), computed with `evalExpr?`;
  `evalArgs?_sound`: a `some` list is a value list of `EvalExprList`.
* `CallTarget program function identifier callee`: the global `identifier` names the internal
  definition `callee` of the program and no parameter or local variable of `function`;
  `ExternalTarget program function identifier externalFunction argumentTypes resultType
  convention`: likewise for an external definition, such as the adapted `lean_is_scalar`.
* `setVariable var x t v`: the reader of the variables after `x = v` at the scalar type `t`.
  `FrameMemory program runtime locals initialMemory memory var`: the locals are allocated in
  `memory`, it preserves the blocks of the memory before the entry, and the variables hold the
  values `var` reads; it survives calls (`FrameMemory.preserved`) and assignments of by-value
  locals (`FrameMemory.assignBy`, at a comparison of types; `FrameMemory.assign` for scalar
  locals: the local blocks are fresh and distinct). `setDeclaredVariable var x t v`: the reader
  after `x = v` at every type `Program.declarationTypeBEq` compares, object pointers included.
* `CallsReturn program runtime function var s pending temps w`: the statement `s`, followed by
  the statements `pending` (`pendingContinuation`), returns `w`: a call-free statement with the
  outcome `.returned w` (`execStmt?`), or `x = e`, `t = g(args)` (where `g` is an internal
  definition, `args` evaluate to `vs` and the call of `g` on `vs` `Computes` `v`, for a header
  function the theorem of its row), `t = e(args)` or `e(args)` (where `e` is an external
  definition, `args` evaluate to `vs` and the external call of `e` on `vs` returns `v` from every
  memory, keeping its blocks), `skip`, `first; second`, a label, `x = e` for a scalar local
  variable `x` or (`assignDeclared`) a local variable of a by-value type, object pointers
  included, or `if (c) a else b`, each followed by the rest, or `switch (d) { cases }`, whose
  selected case returns, or `goto label`, whose label (`findLabel` in the body) is followed by
  statements that return.
* `CallsReturn.steps`: its soundness for the small-step semantics, in a frame entered by the
  Clight1 entry. `computes_of_callsReturn_reader`: a body that `CallsReturn` `w` from every
  temporaries, with a reader of the variables whose every value is the argument of a parameter
  (`ParameterValueMember`), `Computes` `w`; `computes_of_callsReturn` is its case at
  `parameterValue?`, which reads `int`, `long` and `float` parameters.
* `declaredParameterValue? parameters values`: the reader of the parameters of every type that
  `Program.declarationTypeBEq` compares, object pointers such as `lean_object *` included (the
  parameter of `lean_nat_to_int`); `member_of_declaredParameterValue?`: its values are arguments.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

variable (model : Model)

/-- The values of the arguments `args` of a call, each cast to its formal type in `types` with the
operations of `model` at `memory`, as the call step does (`EvalExprList`); `none` when an argument
is outside `evalExpr?`, a cast fails or the lists have different lengths. -/
def evalArgs? (var : Clight.Ident → Clight.CType → Option model.Value)
    (temps : TempEnvironment model) (memory : model.Memory) :
    List Clight.Expr → List Clight.CType → Option (List model.Value)
  | [], [] => some []
  | e :: es, t :: ts =>
    (evalExpr? model var temps memory e).bind fun v =>
      (model.cast v e.typeOf t memory).bind fun c =>
        (evalArgs? var temps memory es ts).map (c :: ·)
  | [], _ :: _ | _ :: _, [] => none

variable {model}

/-- A `some` list of `evalArgs?` is a value list of the arguments in `EvalExprList`, when every
value `var` gives a variable is its value in `EvalExpr`. -/
theorem evalArgs?_sound {var : Clight.Ident → Clight.CType → Option model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model} {memory : model.Memory}
    (hvar : ∀ x type v, var x type = some v →
      EvalExpr model locals temps memory (.variable x type) v) :
    ∀ {args : List Clight.Expr} {types : List Clight.CType} {vs : List model.Value},
      evalArgs? model var temps memory args types = some vs →
        EvalExprList model locals temps memory args types vs
  | [], [], vs, h => by
    simp only [evalArgs?, Option.some.injEq] at h
    subst h
    exact .nil
  | e :: es, t :: ts, vs, h => by
    simp only [evalArgs?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, c, hc, rest, hrest, rfl⟩ := h
    exact .cons (evalExpr?_sound hvar hv) hc (evalArgs?_sound hvar hrest)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [evalArgs?] at h

/-- The arguments `e :: es` evaluate to `c :: cs` at the types `t :: ts` when, at every memory,
`e` evaluates to `v`, `v` is cast to `c` at `t` and `es` evaluate to `cs` at `ts`. -/
theorem evalArgs?_cons_of {var : Clight.Ident → Clight.CType → Option model.Value}
    {temps : TempEnvironment model} {e : Clight.Expr} {es : List Clight.Expr} {t : Clight.CType}
    {ts : List Clight.CType} {v c : model.Value} {cs : List model.Value}
    (hvalue : ∀ memory, evalExpr? model var temps memory e = some v)
    (hcast : ∀ memory, model.cast v e.typeOf t memory = some c)
    (hrest : ∀ memory, evalArgs? model var temps memory es ts = some cs) :
    ∀ memory, evalArgs? model var temps memory (e :: es) (t :: ts) = some (c :: cs) := by
  intro memory
  simp only [evalArgs?, hvalue memory, hcast memory, hrest memory, Option.bind_some,
    Option.map_some]

/-- `return value` returns `w` when, at every memory, `value` evaluates to `u` and `u` is cast
to `w` at the return type. -/
theorem execStmt?_return_of_cast {var : Clight.Ident → Clight.CType → Option model.Value}
    {returnType : Clight.CType} {temps : TempEnvironment model} {value : Clight.Expr}
    {u w : model.Value}
    (hvalue : ∀ memory, evalExpr? model var temps memory value = some u)
    (hcast : ∀ memory, model.cast u value.typeOf returnType memory = some w) :
    ∀ memory, execStmt? model var returnType memory (.return (some value)) temps =
      some (.returned w) := by
  intro memory
  simp only [execStmt?, hvalue memory, hcast memory, Option.bind_some, Option.map_some]

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The global `identifier` called in `function` names the internal definition `callee` of the
program: the definition names of the program are distinct, `(identifier, callee)` is an internal
definition of the program, and no parameter or local variable of `function` is named
`identifier`. -/
structure CallTarget (program : CheckedProgram) (function : Clight.Function)
    (identifier : Clight.Ident) (callee : Clight.Function) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  member : (identifier, .function (.internal callee)) ∈ program.input.definitions
  absent : identifier ∉ (function.parameters ++ function.variables).map Prod.fst

/-- Calling an unshadowed internal definition pushes the caller's frame without changing memory. -/
theorem CallTarget.callStep {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function callee : Clight.Function} {identifier : Clight.Ident}
    (target : CallTarget program function identifier callee)
    {locals : LocalEnvironment (clightModel program runtime)} (unshadowed : locals identifier = none)
    {temps memory arguments values} (evaluated : EvalExprList (clightModel program runtime)
      locals temps memory arguments (callee.parameters.map Prod.snd) values)
    {entry : FunctionEntry (clightModel program runtime)} {result continuation} :
    Step (clightModel program runtime) entry
      (.executing function (.call result (.variable identifier (functionType callee)) arguments)
        continuation locals temps memory) runtime.emptyTrace
      (.calling (.internal callee) values (.call result function locals temps continuation) memory) := by
  have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
  have resolution := laws.functionDefinitionResolution target.namesNodup identifier
    (.internal callee) target.member
  exact .call rfl (.lvalue (.global unshadowed resolution.symbol)
    (laws.fundefDereference (.internal callee) resolution.block)) evaluated
    ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl

/-- The global `identifier` called in `function` names the external definition
`.external externalFunction argumentTypes resultType convention` of the program: the definition
names of the program are distinct, `identifier` is defined as that external function, and no
parameter or local variable of `function` is named `identifier`. -/
structure ExternalTarget (program : CheckedProgram) (function : Clight.Function)
    (identifier : Clight.Ident) (externalFunction : Clight.ExternalFunction)
    (argumentTypes : List Clight.CType) (resultType : Clight.CType)
    (convention : Clight.CallingConvention) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  member : (identifier, .function (.external externalFunction argumentTypes resultType
    convention)) ∈ program.input.definitions
  absent : identifier ∉ (function.parameters ++ function.variables).map Prod.fst

/-- A resolved external call returns to its caller with the actual trace, result and memory of
the runtime transition. The transition need not preserve the heap. -/
theorem ExternalTarget.callSteps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function identifier external argumentTypes resultType convention}
    (target : ExternalTarget program function identifier external argumentTypes resultType convention)
    {locals : LocalEnvironment (clightModel program runtime)} (unshadowed : locals identifier = none)
    {temps memory args values} (evaluated : EvalExprList (clightModel program runtime)
      locals temps memory args argumentTypes values)
    {trace value final} (call : runtime.externalCall external values memory trace value final)
    {entry : FunctionEntry (clightModel program runtime)} {result continuation} :
    Steps (clightModel program runtime) entry
      (.executing function (.call result (.variable identifier (.function argumentTypes resultType convention))
        args) continuation locals temps memory) [runtime.emptyTrace, trace, runtime.emptyTrace]
      (.executing function .skip continuation locals (setOptionalTemp result value temps) final) := by
  have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
  have resolution := laws.functionDefinitionResolution target.namesNodup identifier
    (.external external argumentTypes resultType convention) target.member
  exact .cons (.call rfl (.lvalue (.global unshadowed resolution.symbol)
    (laws.fundefDereference (.external external argumentTypes resultType convention) resolution.block))
    evaluated ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl)
    (.cons (.externalFunction call) (.single .returnState))

/-- The reader `var` after the assignment of `v` to the variable `x` of the scalar type `t`: it
reads `v` at `x` and `t`, nothing at `x` and another type, and `var` at another variable. -/
def setVariable {V : Type} (var : Clight.Ident → Clight.CType → Option V) (x : Clight.Ident)
    (t : Clight.CType) (v : V) : Clight.Ident → Clight.CType → Option V :=
  fun y s => if y = x then (if scalarTypeBEq t s then some v else none) else var y s

/-- The reader `var` after the assignment of `v` to the variable `x` of the type `t`, at every type
that `Program.declarationTypeBEq` compares, object pointers such as `lean_object *` included: it
reads `v` at `x` and `t`, nothing at `x` and another type, and `var` at another variable.
`setVariable` reads only `int`, `long` and `float` variables. -/
def setDeclaredVariable {V : Type} (var : Clight.Ident → Clight.CType → Option V)
    (x : Clight.Ident) (t : Clight.CType) (v : V) : Clight.Ident → Clight.CType → Option V :=
  fun y s => if y = x then (if Program.declarationTypeBEq t s then some v else none) else var y s

/-- The memory `memory` of a frame of `clightModel program runtime` with the locals `locals`,
entered from `initialMemory`: the locals are allocated in it (`LocalAllocationInvariant`), it
preserves the blocks of `initialMemory`, and every value `u` that `var` reads at `x` and `t` is
held by the local `x` of type `t`. -/
structure FrameMemory (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (locals : LocalEnvironment (clightModel program runtime))
    (initialMemory memory : Memory.State)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) : Prop where
  allocated : Memory.LocalAllocationInvariant program.composites locals memory
  preserves : initialMemory.PreservesExistingBlocks memory
  reads : ∀ {x t u}, var x t = some u → ∃ block, locals x = some (block, t) ∧
    (clightModel program runtime).dereference t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield u

namespace FrameMemory

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {locals : LocalEnvironment (clightModel program runtime)} {initialMemory memory : Memory.State}
  {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}

/-- A value that `var` reads is the value of the variable in `EvalExpr`. -/
theorem evalVar (frame : FrameMemory program runtime locals initialMemory memory var) :
    ∀ temps x t u, var x t = some u →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x t) u := by
  intro temps x t u h
  obtain ⟨block, lookup, dereference⟩ := frame.reads h
  exact .lvalue (.local lookup) dereference

/-- A later memory that preserves the blocks of a frame memory is a frame memory with the same
reader (for example after a call, by `Computes`). -/
theorem preserved (frame : FrameMemory program runtime locals initialMemory memory var)
    {later : Memory.State} (preservation : memory.PreservesExistingBlocks later) :
    FrameMemory program runtime locals initialMemory later var where
  allocated := frame.allocated.ofPreservesExistingBlocks preservation
  preserves := frame.preserves.trans preservation
  reads := by
    intro x t u h
    obtain ⟨block, lookup, dereference⟩ := frame.reads h
    have same := preservation.dereferenceLocation (frame.allocated.blockValid lookup) t
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
    refine ⟨block, lookup, ?_⟩
    show Memory.dereferenceLocation t later block _ _ = some u
    rw [← same]
    exact dereference

/-- **Assignment of a variable, at a comparison of types.** Let `typeBEq` hold only of equal types.
In a frame entered by the Clight1 entry, the assignment of a value `v` casted to the by-value type
`t` (object pointers included) to the local `x` of type `t` gives a frame memory with the reader
that reads `v` at `x` and every type `s` with `typeBEq t s`, nothing at `x` and another type, and
`var` at another variable: the local blocks are fresh, so the blocks of the entry memory are
preserved, and distinct locals have distinct blocks, so the other variables keep their values.
`assign` is its case at `scalarTypeBEq` (`setVariable`); at `Program.declarationTypeBEq` it is
the reader `setDeclaredVariable` of `CallsReturn.assignDeclared`. -/
theorem assignBy {typeBEq : Clight.CType → Clight.CType → Bool}
    (sound : ∀ {t s : Clight.CType}, typeBEq t s = true → t = s)
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {entryTemps : TempEnvironment (clightModel program runtime)} {bodyMemory : Memory.State}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    (frame : FrameMemory program runtime locals initialMemory memory var)
    {x : Clight.Ident} {t : Clight.CType} {block : (clightModel program runtime).Block}
    {v : (clightModel program runtime).Value}
    (lookup : locals x = some (block, t)) (byValue : ByValueType t)
    (casted : CastedValue (clightModel program runtime) t v) {assigned : Memory.State}
    (assignment : (clightModel program runtime).assign t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
      assigned) :
    FrameMemory program runtime locals initialMemory assigned
      (fun y s => if y = x then (if typeBEq t s then some v else none) else var y s) where
  allocated := Memory.LocalAllocationInvariant.assign (runtime := runtime) frame.allocated assignment
  preserves := frame.preserves.assignLocation
    (fun valid => functionEntryPreexistingBlockDistinctFromLocals program runtime entry valid
      lookup rfl) assignment
  reads := by
    intro y s u h
    by_cases hy : y = x
    · subst hy
      cases hts : typeBEq t s with
      | false => simp [hts] at h
      | true =>
        cases sound hts
        simp [hts] at h
        subst h
        exact ⟨block, lookup,
          (byValueAssignment program runtime).byValueReadback byValue casted assignment⟩
    · have h' : var y s = some u := by simpa [hy] using h
      obtain ⟨block', lookup', dereference⟩ := frame.reads h'
      refine ⟨block', lookup',
        (assignmentSeparation program runtime).preservesOtherDereference ?_ assignment dereference⟩
      intro equal
      exact hy ((functionEntryLocalBlocksInjective program runtime) entry lookup' lookup equal.symm)

/-- **Assignment of a variable.** In a frame entered by the Clight1 entry, the assignment of a
value `v` casted to the by-value type `t` to the local `x` of type `t` gives a frame memory with
the reader `setVariable var x t v`: the local blocks are fresh, so the blocks of the entry memory
are preserved, and distinct locals have distinct blocks, so the other variables keep their
values (`assignBy` at `scalarTypeBEq`). -/
theorem assign {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {entryTemps : TempEnvironment (clightModel program runtime)} {bodyMemory : Memory.State}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    (frame : FrameMemory program runtime locals initialMemory memory var)
    {x : Clight.Ident} {t : Clight.CType} {block : (clightModel program runtime).Block}
    {v : (clightModel program runtime).Value}
    (lookup : locals x = some (block, t)) (byValue : ByValueType t)
    (casted : CastedValue (clightModel program runtime) t v) {assigned : Memory.State}
    (assignment : (clightModel program runtime).assign t memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
      assigned) :
    FrameMemory program runtime locals initialMemory assigned (setVariable var x t v) :=
  frame.assignBy eq_of_scalarTypeBEq entry lookup byValue casted assignment

end FrameMemory

/-- The continuation that runs the statements `pending` in order, then `continuation`. -/
def pendingContinuation {model : Model} :
    List Clight.Statement → Continuation model → Continuation model
  | [], continuation => continuation
  | statement :: pending, continuation =>
    .sequence statement (pendingContinuation pending continuation)

/-- The pending statements do not change the call continuation. -/
theorem pendingContinuation_callContinuation {model : Model} :
    ∀ (pending : List Clight.Statement) (continuation : Continuation model),
      (pendingContinuation pending continuation).callContinuation =
        continuation.callContinuation
  | [], _ => rfl
  | _ :: pending, continuation => pendingContinuation_callContinuation pending continuation

/-- The statement `statement`, followed by the statements `pending`, returns `w` from the
temporaries `temps` in a frame of `function` of `clightModel program runtime`, through calls of
internal functions, with the reader `var` of the variables:
* `tail`: `statement` has the outcome `.returned w` (`execStmt?`, for every memory);
* `setTemp`: it is `x = value`, `value` evaluates to `u` (`evalExpr?`, for every memory) and the
  pending statements return `w` with `u` in `x`;
* `call`: it is `result = identifier(args)`, where `identifier` names the internal definition
  `callee` (`CallTarget`) at its function type, `args` evaluate to `vs` (`evalArgs?`, for every
  memory), the call of `callee` on `vs` `Computes` `v`, and the pending statements return `w`
  with `v` in `result` (the variables keep their values: `Computes` preserves the existing
  blocks);
* `external`: it is `result = identifier(args)`, or `identifier(args)` when `result` is `none`,
  where `identifier` names the external definition `externalFunction` at the argument types
  `argumentTypes`, the result type `resultType` and the calling convention `convention`
  (`ExternalTarget`), `args` evaluate to `vs` at `argumentTypes` (`evalArgs?`, for every memory),
  from every memory the external call of `externalFunction` on `vs` returns `v` with some trace
  in a memory that preserves the existing blocks (as the adapted `lean_is_scalar` does on a
  tagged word: `IsScalarRuntimeLayer.tagged_external`), and the pending statements return `w`
  with `v` in `result` (`setOptionalTemp`);
* `next`: it is `skip` and the first pending statement, followed by the others, returns `w`;
* `sequence`: it is `first; second` and `first`, followed by `second` and the pending statements,
  returns `w`;
* `label`: it is the label of a body that returns `w`;
* `assign`: it is `x = value` for a local variable `x` of the scalar type `t`, `value` evaluates
  to `u` and casts to `v` at `t` (for every memory), and the pending statements return `w` with
  the reader `setVariable var x t v`;
* `assignDeclared`: it is `x = value` for a local variable `x` of a by-value type `t`, object
  pointers such as `lean_object *` included, `value` evaluates to `u` and casts to `v` at `t` (for
  every memory), and the pending statements return `w` with the reader
  `setDeclaredVariable var x t v`;
* `ifThenElse`: the condition evaluates to `u`, whose truth value is `decision` (for every
  memory), and the branch `decision` selects returns `w`;
* `switch`: it is `switch (d) { cases }`, `d` evaluates to `u` (for every memory), whose switch
  argument (`switchArgument`) is `argument`, and the statements from the case that `argument`
  selects (`selectSwitch`) to the end of `cases` (`sequenceOfLabeledStatements`), with no pending
  statement, return `w`: the selected case returns, so neither a `break` nor the end of the
  switch is reached, and the statements after the switch are not run;
* `goto`: it is `goto label`, the body of `function` has the label `label` at `statement` with
  the statements `pending'` after it, from every continuation (`findLabel`, which reaches it
  through sequences, branches and labels), and `statement`, followed by `pending'`, returns `w`:
  the statements `pending` after the `goto` are not run. -/
inductive CallsReturn (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        (clightModel program runtime).Value → Prop where
  | tail {var statement pending temps w}
      (h : ∀ memory, execStmt? (clightModel program runtime) var function.returnType memory
        statement temps = some (.returned w)) :
      CallsReturn program runtime function var statement pending temps w
  | setTemp {var x value pending temps u w}
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set x u) w) :
      CallsReturn program runtime function var (.setTemp x value) pending temps w
  | call {var result identifier callee args pending temps vs v w}
      (target : CallTarget program function identifier callee)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (hcallee : Computes program runtime callee vs v)
      (hrest : CallsReturn program runtime function var .skip pending (temps.set result v) w) :
      CallsReturn program runtime function var
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending temps w
  | external {var result identifier externalFunction argumentTypes resultType convention args
      pending temps vs v w}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        argumentTypes = some vs)
      (hcall : ∀ memory : Memory.State, ∃ trace callMemory,
        memory.PreservesExistingBlocks callMemory ∧
          (clightModel program runtime).externalCall externalFunction vs memory trace v
            callMemory)
      (hrest : CallsReturn program runtime function var .skip pending
        (setOptionalTemp result v temps) w) :
      CallsReturn program runtime function var
        (.call result (.variable identifier (.function argumentTypes resultType convention))
          args)
        pending temps w
  | next {var statement pending temps w}
      (hrest : CallsReturn program runtime function var statement pending temps w) :
      CallsReturn program runtime function var .skip (statement :: pending) temps w
  | sequence {var first second pending temps w}
      (hrest : CallsReturn program runtime function var first (second :: pending) temps w) :
      CallsReturn program runtime function var (.sequence first second) pending temps w
  | label {var name body pending temps w}
      (hbody : CallsReturn program runtime function var body pending temps w) :
      CallsReturn program runtime function var (.label name body) pending temps w
  | assign {var x t value pending temps u v w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
      (hrest : CallsReturn program runtime function (setVariable var x t v) .skip pending temps w) :
      CallsReturn program runtime function var (.assign (.variable x t) value) pending temps w
  | assignDeclared {var x t value pending temps u v w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : ClightSemantics.ByValueType t)
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
      (hrest : CallsReturn program runtime function (setDeclaredVariable var x t v) .skip pending
        temps w) :
      CallsReturn program runtime function var (.assign (.variable x t) value) pending temps w
  | ifThenElse {var condition thenBranch elseBranch pending temps u decision w}
      (hcondition : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory condition = some u)
      (hbool : ∀ memory,
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
      (hbranch : CallsReturn program runtime function var
        (if decision then thenBranch else elseBranch) pending temps w) :
      CallsReturn program runtime function var (.ifThenElse condition thenBranch elseBranch)
        pending temps w
  | switch {var discriminant cases pending temps u argument w}
      (hdiscriminant : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory discriminant = some u)
      (hargument : (clightModel program runtime).switchArgument u discriminant.typeOf =
        some argument)
      (hcase : CallsReturn program runtime function var
        (sequenceOfLabeledStatements (selectSwitch argument cases)) [] temps w) :
      CallsReturn program runtime function var (.switch discriminant cases) pending temps w
  | goto {var label pending temps statement pending' w}
      (hfind : ∀ continuation : Continuation (clightModel program runtime),
        findLabel label function.body continuation =
          some (statement, pendingContinuation pending' continuation))
      (hrest : CallsReturn program runtime function var statement pending' temps w) :
      CallsReturn program runtime function var (.goto label) pending temps w

/-- **Soundness of `CallsReturn`.** In a frame of `function` entered by the Clight1 entry from
`initialMemory` into `locals`, a statement that `CallsReturn` `w` followed by the statements
`pending`, executed in a frame memory for `var` (`FrameMemory`) before `pending` and any
continuation, returns `w` to the call continuation of that continuation, in a memory that
preserves the blocks of `initialMemory`. -/
theorem CallsReturn.steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value}
    (h : CallsReturn program runtime function var statement pending temps w) :
    ∀ {memory : Memory.State}, FrameMemory program runtime locals initialMemory memory var →
      ∃ finalMemory : Memory.State, initialMemory.PreservesExistingBlocks finalMemory ∧
        ∀ continuation : Continuation (clightModel program runtime),
          ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.executing function statement (pendingContinuation pending continuation) locals
              temps memory) traces
            (.returning w continuation.callContinuation finalMemory) := by
  induction h with
  | @tail var statement pending temps w h =>
    intro memory frame
    obtain ⟨finalMemory, free⟩ :=
      frame.allocated.freeLocalsExists ((functionEntryLocalBlocksInjective program runtime) entry)
    refine ⟨finalMemory,
      frame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
        free, fun continuation => ?_⟩
    have reaches := execStmt?_sound (entry := Clight1FunctionEntry program runtime)
      frame.evalVar _ _ (pendingContinuation pending continuation) _ (h memory) finalMemory free
    rw [pendingContinuation_callContinuation] at reaches
    exact reaches
  | setTemp hvalue _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.setTemp (evalExpr?_sound (frame.evalVar _) (hvalue memory))) steps⟩
  | @call var result identifier callee args pending temps vs v w target hargs hcallee _ ih =>
    intro memory frame
    obtain ⟨callMemory, preservation, run⟩ := hcallee.callReturn memory
    obtain ⟨finalMemory, finalPreservation, restRun⟩ := ih (frame.preserved preservation)
    refine ⟨finalMemory, finalPreservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ :=
      run function result locals temps (pendingContinuation pending continuation)
    obtain ⟨restTraces, restSteps⟩ := restRun continuation
    exact ⟨_, .cons (target.callStep (FunctionEntry1.localAbsent entry target.absent)
      (evalArgs?_sound (frame.evalVar temps) (hargs memory))) <|
      steps.trans restSteps⟩
  | @external var result identifier externalFunction argumentTypes resultType convention args
      pending temps vs v w target hargs hcall _ ih =>
    intro memory frame
    obtain ⟨trace, callMemory, preservation, hexternal⟩ := hcall memory
    obtain ⟨finalMemory, finalPreservation, restRun⟩ := ih (frame.preserved preservation)
    refine ⟨finalMemory, finalPreservation, fun continuation => ?_⟩
    obtain ⟨restTraces, restSteps⟩ := restRun continuation
    exact ⟨_, (target.callSteps (FunctionEntry1.localAbsent entry target.absent)
      (evalArgs?_sound (frame.evalVar temps) (hargs memory)) hexternal).trans restSteps⟩
  | next _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .skipSequence steps⟩
  | sequence _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .sequence steps⟩
  | label _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .label steps⟩
  | @assign var x t value pending temps u v w hlocal byValue hvalue hcast _ ih =>
    intro memory frame
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry hlocal
    have byValueT := byValueType_of_scalarTypeBEq byValue
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := v) byValueT lookup
    have casted := (byValueAssignment program runtime).castedAfterCast (hcast memory)
    obtain ⟨finalMemory, preservation, restRun⟩ :=
      ih (frame.assign entry lookup byValueT casted assignment)
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.assign (.local lookup) (evalExpr?_sound (frame.evalVar temps)
      (hvalue memory)) (hcast memory) assignment) steps⟩
  | @assignDeclared var x t value pending temps u v w hlocal byValue hvalue hcast _ ih =>
    intro memory frame
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry hlocal
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := v) byValue lookup
    have casted := (byValueAssignment program runtime).castedAfterCast (hcast memory)
    obtain ⟨finalMemory, preservation, restRun⟩ :=
      ih (frame.assignBy Program.eq_of_declarationTypeBEq entry lookup byValue casted assignment)
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.assign (.local lookup) (evalExpr?_sound (frame.evalVar temps)
      (hvalue memory)) (hcast memory) assignment) steps⟩
  | ifThenElse hcondition hbool _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.ifThenElse (evalExpr?_sound (frame.evalVar _) (hcondition memory))
      (hbool memory)) steps⟩
  | @switch var discriminant cases pending temps u argument w hdiscriminant hargument _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, caseRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := caseRun (.switch (pendingContinuation pending continuation))
    have outer : (Continuation.switch (pendingContinuation pending continuation)).callContinuation =
        continuation.callContinuation :=
      pendingContinuation_callContinuation pending continuation
    rw [outer] at steps
    exact ⟨_, .cons (.switch (evalExpr?_sound (frame.evalVar _) (hdiscriminant memory))
      hargument) steps⟩
  | @goto var label pending temps statement pending' w hfind _ ih =>
    intro memory frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation.callContinuation
    rw [Continuation.callContinuation_callContinuation] at steps
    have found : findLabel label function.body
        (pendingContinuation pending continuation).callContinuation =
          some (statement, pendingContinuation pending' continuation.callContinuation) := by
      rw [pendingContinuation_callContinuation]
      exact hfind _
    exact ⟨_, .cons (.goto found) steps⟩

/-- A parameter that `ParameterValueMember` names is in the parameter list. -/
theorem mem_of_parameterValueMember {x : Clight.Ident} {t : Clight.CType} {v : model.Value} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value},
      ParameterValueMember x t v parameters values → (x, t) ∈ parameters
  | _, _, .head _ _ => List.mem_cons_self
  | _, _, .tail _ _ _ member => List.mem_cons_of_mem _ (mem_of_parameterValueMember member)

/-- The argument of a parameter (`ParameterValueMember`) of canonical arguments is canonical for
the type of the parameter. -/
theorem castedValue_of_parameterValueMember {x : Clight.Ident} {t : Clight.CType}
    {v : model.Value} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value},
      ParametersCasted model parameters values →
        ParameterValueMember x t v parameters values → CastedValue model t v
  | _, _, casted, .head _ _ => casted.1
  | _, _, casted, .tail _ _ _ member => castedValue_of_parameterValueMember casted.2 member

/-- A parameter paired with a value by `List.zip` is a parameter with its argument
(`ParameterValueMember`). -/
theorem parameterValueMember_of_mem_zip :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value}
      {entry : (Clight.Ident × Clight.CType) × model.Value},
      entry ∈ parameters.zip values →
        ParameterValueMember entry.1.1 entry.1.2 entry.2 parameters values
  | _ :: _, _ :: _, _, member => by
    rw [List.zip_cons_cons, List.mem_cons] at member
    rcases member with rfl | member
    · exact .head _ _
    · exact .tail _ _ _ (parameterValueMember_of_mem_zip member)
  | [], _, _, member | _ :: _, [], _, member => by simp at member

/-- The variable reader of a function entered on `values`, at parameters of every type that
`Program.declarationTypeBEq` compares, object pointers such as `lean_object *` included: the first
parameter named `x` of the type `t` reads the argument at its position, and there is no value
when there is no such parameter. `parameterValue?` reads only `int`, `long` and `float`
parameters. -/
def declaredParameterValue? {V : Type} (parameters : List (Clight.Ident × Clight.CType))
    (values : List V) (x : Clight.Ident) (t : Clight.CType) : Option V :=
  ((parameters.zip values).find? fun entry =>
    decide (entry.1.1 = x) && Program.declarationTypeBEq entry.1.2 t).map Prod.snd

/-- A value `declaredParameterValue?` reads is the argument of that parameter
(`ParameterValueMember`). -/
theorem member_of_declaredParameterValue? {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value} {x : Clight.Ident} {t : Clight.CType} {v : model.Value}
    (h : declaredParameterValue? parameters values x t = some v) :
    ParameterValueMember x t v parameters values := by
  obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have test := List.find?_some found
  simp only [Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨rfl, sameType⟩ := test
  cases Program.eq_of_declarationTypeBEq sameType
  exact parameterValueMember_of_mem_zip (List.mem_of_find?_eq_some found)

/-- `declaredParameterValue?` reads the first argument at the first parameter, at every type
that `Program.declarationTypeBEq` compares with itself (object pointers such as
`lean_object *` included). -/
theorem declaredParameterValue?_cons_self {V : Type} {x : Clight.Ident} {t : Clight.CType} {v : V}
    (parameters : List (Clight.Ident × Clight.CType)) (values : List V)
    (sameType : Program.declarationTypeBEq t t = true) :
    declaredParameterValue? ((x, t) :: parameters) (v :: values) x t = some v := by
  simp [declaredParameterValue?, sameType]

/-- **The frame of a function entry.** After the Clight1 entry of `function` on `arguments` into
`locals` from `initialMemory` to `bodyMemory`, with by-value parameter types and `arguments`
canonical for them, `bodyMemory` is a frame memory for every reader `var` whose values are
arguments of their parameters (`ParameterValueMember`). -/
theorem FrameMemory.ofFunctionEntry {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals temps bodyMemory)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments) :
    FrameMemory program runtime locals initialMemory bodyMemory var where
  allocated := Memory.functionEntry_localAllocationInvariant program runtime entry
  preserves := Memory.functionEntry_preservesExistingBlocks program runtime entry
  reads := by
    intro x t u h
    have member := reads h
    exact entry.parameterDereference (assignmentSeparation program runtime)
      ((functionEntryLocalBlocksInjective program runtime) entry) member
      ((byValueAssignment program runtime).byValueReadback
        (byValue _ (mem_of_parameterValueMember member))
        (castedValue_of_parameterValueMember casted member))

/-- **Bodies that call functions, at a parameter reader.** Let the parameter and local variable
names of `function` be duplicate-free, its parameters have by-value types and be as many as
`arguments`, and `arguments` be canonical for the parameter types. Let every value that the
reader `var` reads at `x` and `t` be the argument of the parameter `x` of type `t`
(`ParameterValueMember`), as for `parameterValue?` and for `declaredParameterValue?`, which
reads object-pointer parameters too. When the body `CallsReturn` `w` from every temporaries,
with the reader `var` and no pending statement, the call of `function` on `arguments`
`Computes` `w`. -/
theorem computes_of_callsReturn_reader {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments)
    (body : ∀ temps, CallsReturn program runtime function var function.body [] temps w) :
    Computes program runtime function arguments w := by
  intro initialMemory
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments initialMemory namesNodup byValue
      length_eq
  obtain ⟨finalMemory, preservation, run⟩ :=
    (body temps).steps entry (.ofFunctionEntry entry byValue casted reads)
  refine ⟨finalMemory, preservation, fun continuation => ?_⟩
  obtain ⟨traces, steps⟩ := run continuation
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

/-- **Bodies that call functions.** Let the parameter and local variable names of `function` be
duplicate-free, its parameters have by-value types and be as many as `arguments`, and
`arguments` be canonical for the parameter types (as in `computes_of_execStmt?`). When the body
`CallsReturn` `w` from every temporaries, with the parameter reader `parameterValue?` and no
pending statement, the call of `function` on `arguments` `Computes` `w`. -/
theorem computes_of_callsReturn {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {w : (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (body : ∀ temps, CallsReturn program runtime function
      (parameterValue? function.parameters arguments) function.body [] temps w) :
    Computes program runtime function arguments w :=
  computes_of_callsReturn_reader namesNodup byValue length_eq casted
    (fun h => (member_of_parameterValue? h).1) body

end CertiLean.Runtime.Header.Inline

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.Runtime.Header.Inline.setVariable
