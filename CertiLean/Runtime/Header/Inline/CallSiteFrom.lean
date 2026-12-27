/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.FrameOwned

/-!
# Bodies that call functions, from a set of states

`CallsReturn` (`Runtime.Header.Inline.CallSite`) fixes the temporaries and the reader of the
variables, and each of its premises holds for every memory: a value that depends on the memory,
such as the fresh pointer of an allocation (`.pointer memory.nextBlock 0`), cannot be in a
temporary or a variable, and a later read of the allocated block cannot be stated. This module
states the judgment over a predicate `S` of the states (memory, reader of the variables,
temporaries) the statement runs from, each premise quantified over the states of `S`.

* `CallReturnsFrom program runtime callee arguments memory finalMemory v`: the call of the
  internal function `callee` on `arguments` from `memory` returns `v` in `finalMemory` to the call
  continuation of every continuation; `Computes` gives one for every memory
  (`Computes.callReturnsFrom`).
* `CallsReturnFrom program runtime function locals statement pending S w`: the statement, followed
  by the statements `pending`, returns `w` from every state of `S`, in a frame of `function` whose
  local variables are `locals`: the constructors of `CallsReturn`, each over the states of `S` and
  with the predicate of the states after its step, a call with its own run from the calling
  memory (`CallReturnsFrom`), an assignment with the memory of the store into the variable's block
  of `locals`, a branch and a switch with a predicate per decision and per case.
* `CallsReturnOwned program runtime function locals owned statement pending S w`: the
  constructors of `CallsReturnFrom`, whose call and external premises preserve the blocks outside
  a set `owned` of blocks of the frame (`PreservesBlocksOutside`, in
  `Runtime.Header.Inline.FrameOwned`) instead of every block: a call may write into an owned block
  or free it. `callFramed` accepts a callee execution that has already returned to the caller's
  `skip` with the result temporary set, rather than one that stops at the returning state.
  `CallsReturnOwned.steps`: its soundness, in a frame entered by the Clight1 entry into `locals`,
  from a state of `S` whose memory is a frame memory that owns `owned` (`OwnedFrameMemory`), to a
  memory that preserves the blocks of the memory before the entry outside `owned`.
  `CallsReturnOwned.externalPreserving`: an external call that preserves every block is one of
  `CallsReturnOwned`. `CallsReturnFrom.callsReturnOwned`: SCOPE of the embedding: every
  `CallsReturnFrom` derivation is a `CallsReturnOwned` derivation at every `owned`.
* `CallsReturnFrom.steps`: its soundness for the small-step semantics, in a frame entered by the
  Clight1 entry into `locals`, from a state of `S` whose memory is a frame memory for its reader
  (`CallsReturnOwned.steps` at no owned block).
* `CallsReturn.callsReturnFrom`: SCOPE of the embedding: every `CallsReturn` derivation at the
  reader `var` and the temporaries `temps` is a `CallsReturnFrom` derivation from the states
  `fun _ var' temps' => var' = var ∧ temps' = temps` (every memory), at every `locals`.
* `computes_of_callsReturnFrom`: a body that `CallsReturnFrom` `w` with no pending statement from
  a predicate that holds of the state after each entry `Computes` `w`.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The call of the internal function `callee` on `arguments` from `memory` returns `v` to the call
continuation of every continuation, in the memory `finalMemory`, in the concrete model
`clightModel program runtime` with the Clight1 entry (the run of `Computes` from one memory). -/
def CallReturnsFrom (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (callee : Clight.Function) (arguments : List (clightModel program runtime).Value)
    (memory finalMemory : Memory.State) (v : (clightModel program runtime).Value) : Prop :=
  ∀ continuation : Continuation (clightModel program runtime),
    ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal callee) arguments continuation memory) traces
      (.returning v continuation.callContinuation finalMemory)

/-- Resume a caller that asks for the result of a call from this memory. -/
theorem CallReturnsFrom.resume {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {callee : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {memory finalMemory : Memory.State} {value : (clightModel program runtime).Value}
    (returns : CallReturnsFrom program runtime callee arguments memory finalMemory value)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (locals : LocalEnvironment (clightModel program runtime))
    (temps : TempEnvironment (clightModel program runtime))
    (continuation : Continuation (clightModel program runtime)) :
    ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal callee) arguments (.call (some temporary) caller locals temps continuation) memory)
      traces (.executing caller .skip continuation locals (temps.set temporary value) finalMemory) := by
  obtain ⟨_, steps⟩ := returns (.call (some temporary) caller locals temps continuation)
  exact ⟨_, steps.trans (.single .returnState)⟩

/-- `Computes` gives, from every memory, a memory that preserves its blocks and a run of the call
that returns there. -/
theorem Computes.callReturnsFrom {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {callee : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {v : (clightModel program runtime).Value} (h : Computes program runtime callee arguments v)
    (memory : Memory.State) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime callee arguments memory finalMemory v :=
  h memory

/-- The statement `statement`, followed by the statements `pending`, returns `w` from every state
of `S` (a memory, a reader of the variables and temporaries) in a frame of `function` of
`clightModel program runtime` whose local variables are `locals`, through calls of functions:
* `tail`: from every state of `S`, `statement` has the outcome `.returned w` (`execStmt?`);
* `setTemp`: it is `x = value`; from every state of `S`, `value` evaluates to some `u` and the
  state with `u` in `x` is a state of `S'`, from which the pending statements return `w`;
* `call`: it is `result = identifier(args)`, where `identifier` names the internal definition
  `callee` (`CallTarget`) at its function type; from every state of `S`, `args` evaluate to some
  `vs`, the call of `callee` on `vs` from the memory returns some `v` in a memory that preserves
  its blocks (`CallReturnsFrom`), and that memory with `v` in `result` is a state of `S'`, from
  which the pending statements return `w`;
* `external`: it is `result = identifier(args)`, or `identifier(args)` when `result` is `none`,
  where `identifier` names an external definition (`ExternalTarget`); from every state of `S`,
  `args` evaluate to some `vs`, the external call on `vs` from the memory returns some `v` with
  some trace in a memory that preserves its blocks, and that memory with `v` in `result`
  (`setOptionalTemp`) is a state of `S'`;
* `next`, `sequence`, `label`: as in `CallsReturn`, at the same states;
* `assign`: it is `x = value` for a local variable `x` of the scalar type `t`; from every state
  of `S`, `value` evaluates to some `u` that casts to some `v` at `t`, and for every store of `v`
  into the block of `x` in `locals`, the memory after it, with the reader
  `setVariable var x t v`, is a state of `S'`;
* `assignDeclared`: likewise for a local variable of a by-value type (object pointers included),
  with the reader `setDeclaredVariable var x t v`;
* `ifThenElse`: from every state of `S`, the condition evaluates to some `u` whose truth value is
  some `decision`, and the state is one of `thenStates` or `elseStates` as `decision` says, from
  which the branch returns `w`;
* `switch`: it is `switch (d) { cases }`; from every state of `S`, `d` evaluates to some `u` whose
  switch argument is some `argument`, and the state is one of `caseStates argument`, from which
  the statements from the case `argument` selects to the end of `cases`, with no pending
  statement, return `w`;
* `goto`: it is `goto label`; at every continuation, `label` is found in the body of `function`
  at some `statement` with the pending statements `pending'`, and `statement` followed by
  `pending'` returns `w` from the states of `S`. -/
inductive CallsReturnFrom (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (locals : LocalEnvironment (clightModel program runtime)) :
    Clight.Statement → List Clight.Statement →
      (Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop) →
        (clightModel program runtime).Value → Prop where
  | tail {statement pending S w}
      (h : ∀ memory var temps, S memory var temps →
        execStmt? (clightModel program runtime) var function.returnType memory statement temps =
          some (.returned w)) :
      CallsReturnFrom program runtime function locals statement pending S w
  | setTemp {x value pending S S' w}
      (hvalue : ∀ memory var temps, S memory var temps → ∃ u,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
          S' memory var (temps.set x u))
      (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
      CallsReturnFrom program runtime function locals (.setTemp x value) pending S w
  | call {result identifier callee args pending S S' w}
      (target : CallTarget program function identifier callee)
      (hcall : ∀ memory var temps, S memory var temps → ∃ vs v finalMemory,
        evalArgs? (clightModel program runtime) var temps memory args
          (callee.parameters.map Prod.snd) = some vs ∧
        memory.PreservesExistingBlocks finalMemory ∧
        CallReturnsFrom program runtime callee vs memory finalMemory v ∧
        S' finalMemory var (temps.set result v))
      (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
      CallsReturnFrom program runtime function locals
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending S w
  | external {result identifier externalFunction argumentTypes resultType convention args
      pending S S' w}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (hcall : ∀ memory var temps, S memory var temps → ∃ vs,
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes = some vs ∧
        ∃ trace callMemory v, memory.PreservesExistingBlocks callMemory ∧
          (clightModel program runtime).externalCall externalFunction vs memory trace v
            callMemory ∧
          S' callMemory var (setOptionalTemp result v temps))
      (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
      CallsReturnFrom program runtime function locals
        (.call result (.variable identifier (.function argumentTypes resultType convention))
          args)
        pending S w
  | next {statement pending S w}
      (hrest : CallsReturnFrom program runtime function locals statement pending S w) :
      CallsReturnFrom program runtime function locals .skip (statement :: pending) S w
  | sequence {first second pending S w}
      (hrest : CallsReturnFrom program runtime function locals first (second :: pending) S w) :
      CallsReturnFrom program runtime function locals (.sequence first second) pending S w
  | label {name body pending S w}
      (hbody : CallsReturnFrom program runtime function locals body pending S w) :
      CallsReturnFrom program runtime function locals (.label name body) pending S w
  | assign {x t value pending S S' w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hassign : ∀ memory var temps, S memory var temps → ∃ u v,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
        (clightModel program runtime).cast u value.typeOf t memory = some v ∧
        ∀ block assigned, locals x = some (block, t) →
          (clightModel program runtime).assign t memory block
            (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
            assigned →
          S' assigned (setVariable var x t v) temps)
      (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
      CallsReturnFrom program runtime function locals (.assign (.variable x t) value) pending S w
  | assignDeclared {x t value pending S S' w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : ClightSemantics.ByValueType t)
      (hassign : ∀ memory var temps, S memory var temps → ∃ u v,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
        (clightModel program runtime).cast u value.typeOf t memory = some v ∧
        ∀ block assigned, locals x = some (block, t) →
          (clightModel program runtime).assign t memory block
            (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
            assigned →
          S' assigned (setDeclaredVariable var x t v) temps)
      (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
      CallsReturnFrom program runtime function locals (.assign (.variable x t) value) pending S w
  | ifThenElse {condition thenBranch elseBranch pending S thenStates elseStates w}
      (hcondition : ∀ memory var temps, S memory var temps → ∃ u decision,
        evalExpr? (clightModel program runtime) var temps memory condition = some u ∧
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision ∧
        (if decision then thenStates else elseStates) memory var temps)
      (hthen : CallsReturnFrom program runtime function locals thenBranch pending thenStates w)
      (helse : CallsReturnFrom program runtime function locals elseBranch pending elseStates w) :
      CallsReturnFrom program runtime function locals
        (.ifThenElse condition thenBranch elseBranch) pending S w
  | switch {discriminant cases pending S w}
      {caseStates : Int → Memory.State →
        (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
          TempEnvironment (clightModel program runtime) → Prop}
      (hdiscriminant : ∀ memory var temps, S memory var temps → ∃ u argument,
        evalExpr? (clightModel program runtime) var temps memory discriminant = some u ∧
        (clightModel program runtime).switchArgument u discriminant.typeOf = some argument ∧
        caseStates argument memory var temps)
      (hcase : ∀ argument, CallsReturnFrom program runtime function locals
        (sequenceOfLabeledStatements (selectSwitch argument cases)) [] (caseStates argument) w) :
      CallsReturnFrom program runtime function locals (.switch discriminant cases) pending S w
  | goto {label pending S statement pending' w}
      (hfind : ∀ continuation : Continuation (clightModel program runtime),
        findLabel label function.body continuation =
          some (statement, pendingContinuation pending' continuation))
      (hrest : CallsReturnFrom program runtime function locals statement pending' S w) :
      CallsReturnFrom program runtime function locals (.goto label) pending S w

/-- The statement `statement`, followed by the statements `pending`, returns `w` from every state
of `S` in a frame of `function` of `clightModel program runtime` whose local variables are
`locals` and that owns the blocks of `owned`: the constructors of `CallsReturnFrom`, at the same
premises, except that the memory after a call (`call`) or an external call (`external`) need only
preserve the blocks of the calling memory outside `owned` (`PreservesBlocksOutside`): a call may
write into an owned block or free it. -/
inductive CallsReturnOwned (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (locals : LocalEnvironment (clightModel program runtime))
    (owned : Concrete.Block → Prop) :
    Clight.Statement → List Clight.Statement →
      (Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop) →
        (clightModel program runtime).Value → Prop where
  | tail {statement pending S w}
      (h : ∀ memory var temps, S memory var temps →
        execStmt? (clightModel program runtime) var function.returnType memory statement temps =
          some (.returned w)) :
      CallsReturnOwned program runtime function locals owned statement pending S w
  | setTemp {x value pending S S' w}
      (hvalue : ∀ memory var temps, S memory var temps → ∃ u,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
          S' memory var (temps.set x u))
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned (.setTemp x value) pending S w
  | call {result identifier callee args pending S S' w}
      (target : CallTarget program function identifier callee)
      (hcall : ∀ memory var temps, S memory var temps → ∃ vs v finalMemory,
        evalArgs? (clightModel program runtime) var temps memory args
          (callee.parameters.map Prod.snd) = some vs ∧
        memory.PreservesBlocksOutside owned finalMemory ∧
        CallReturnsFrom program runtime callee vs memory finalMemory v ∧
        S' finalMemory var (temps.set result v))
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending S w
  | callFramed {result identifier callee args pending S S' w}
      (target : CallTarget program function identifier callee)
      (hcall : ∀ memory var temps, S memory var temps → ∃ vs v finalMemory,
        evalArgs? (clightModel program runtime) var temps memory args
          (callee.parameters.map Prod.snd) = some vs ∧
        memory.PreservesBlocksOutside owned finalMemory ∧
        Nonempty (RuntimeRefinement.CalleeExecution (clightModel program runtime)
          (Clight1FunctionEntry program runtime) callee vs v result locals temps memory finalMemory) ∧
        S' finalMemory var (temps.set result v))
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending S w
  | external {result identifier externalFunction argumentTypes resultType convention args
      pending S S' w}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (hcall : ∀ memory var temps, S memory var temps → ∃ vs,
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes = some vs ∧
        ∃ trace callMemory v, memory.PreservesBlocksOutside owned callMemory ∧
          (clightModel program runtime).externalCall externalFunction vs memory trace v
            callMemory ∧
          S' callMemory var (setOptionalTemp result v temps))
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned
        (.call result (.variable identifier (.function argumentTypes resultType convention))
          args)
        pending S w
  | next {statement pending S w}
      (hrest : CallsReturnOwned program runtime function locals owned statement pending S w) :
      CallsReturnOwned program runtime function locals owned .skip (statement :: pending) S w
  | sequence {first second pending S w}
      (hrest :
        CallsReturnOwned program runtime function locals owned first (second :: pending) S w) :
      CallsReturnOwned program runtime function locals owned (.sequence first second) pending S w
  | label {name body pending S w}
      (hbody : CallsReturnOwned program runtime function locals owned body pending S w) :
      CallsReturnOwned program runtime function locals owned (.label name body) pending S w
  | assign {x t value pending S S' w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hassign : ∀ memory var temps, S memory var temps → ∃ u v,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
        (clightModel program runtime).cast u value.typeOf t memory = some v ∧
        ∀ block assigned, locals x = some (block, t) →
          (clightModel program runtime).assign t memory block
            (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
            assigned →
          S' assigned (setVariable var x t v) temps)
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned (.assign (.variable x t) value)
        pending S w
  | assignDeclared {x t value pending S S' w}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : ClightSemantics.ByValueType t)
      (hassign : ∀ memory var temps, S memory var temps → ∃ u v,
        evalExpr? (clightModel program runtime) var temps memory value = some u ∧
        (clightModel program runtime).cast u value.typeOf t memory = some v ∧
        ∀ block assigned, locals x = some (block, t) →
          (clightModel program runtime).assign t memory block
            (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
            assigned →
          S' assigned (setDeclaredVariable var x t v) temps)
      (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
      CallsReturnOwned program runtime function locals owned (.assign (.variable x t) value)
        pending S w
  | ifThenElse {condition thenBranch elseBranch pending S thenStates elseStates w}
      (hcondition : ∀ memory var temps, S memory var temps → ∃ u decision,
        evalExpr? (clightModel program runtime) var temps memory condition = some u ∧
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision ∧
        (if decision then thenStates else elseStates) memory var temps)
      (hthen :
        CallsReturnOwned program runtime function locals owned thenBranch pending thenStates w)
      (helse :
        CallsReturnOwned program runtime function locals owned elseBranch pending elseStates w) :
      CallsReturnOwned program runtime function locals owned
        (.ifThenElse condition thenBranch elseBranch) pending S w
  | switch {discriminant cases pending S w}
      {caseStates : Int → Memory.State →
        (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
          TempEnvironment (clightModel program runtime) → Prop}
      (hdiscriminant : ∀ memory var temps, S memory var temps → ∃ u argument,
        evalExpr? (clightModel program runtime) var temps memory discriminant = some u ∧
        (clightModel program runtime).switchArgument u discriminant.typeOf = some argument ∧
        caseStates argument memory var temps)
      (hcase : ∀ argument, CallsReturnOwned program runtime function locals owned
        (sequenceOfLabeledStatements (selectSwitch argument cases)) [] (caseStates argument) w) :
      CallsReturnOwned program runtime function locals owned (.switch discriminant cases) pending
        S w
  | goto {label pending S statement pending' w}
      (hfind : ∀ continuation : Continuation (clightModel program runtime),
        findLabel label function.body continuation =
          some (statement, pendingContinuation pending' continuation))
      (hrest : CallsReturnOwned program runtime function locals owned statement pending' S w) :
      CallsReturnOwned program runtime function locals owned (.goto label) pending S w

/-- **An external call that preserves every block.** An external call after which the memory
preserves every block of the calling memory (the premise of `CallsReturnFrom.external`) is an
external call of `CallsReturnOwned` at every owned set (`PreservesExistingBlocks.outside`). -/
theorem CallsReturnOwned.externalPreserving {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result : Option Clight.Ident} {identifier : Clight.Ident}
    {externalFunction : Clight.ExternalFunction} {argumentTypes : List Clight.CType}
    {resultType : Clight.CType} {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (target : ExternalTarget program function identifier externalFunction argumentTypes
      resultType convention)
    (hcall : ∀ memory var temps, S memory var temps → ∃ vs,
      evalArgs? (clightModel program runtime) var temps memory args argumentTypes = some vs ∧
      ∃ trace callMemory v, memory.PreservesExistingBlocks callMemory ∧
        (clightModel program runtime).externalCall externalFunction vs memory trace v
          callMemory ∧
        S' callMemory var (setOptionalTemp result v temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨vs, hargs, trace, callMemory, v, preservation, hexternal, hS'⟩ :=
      hcall memory var temps hS
    exact ⟨vs, hargs, trace, callMemory, v, preservation.outside owned, hexternal, hS'⟩) hrest

/-- **Soundness of `CallsReturnOwned`.** In a frame of `function` entered by the Clight1 entry
from `initialMemory` into `locals`, a statement that `CallsReturnOwned` `w` from the states `S`
at the owned set `owned`, followed by the statements `pending`, executed from a state of `S`
whose memory is a frame memory for its reader that owns `owned` (`OwnedFrameMemory`), before
`pending` and any continuation, returns `w` to the call continuation of that continuation, in a
memory that preserves the blocks of `initialMemory` outside `owned`. -/
theorem CallsReturnOwned.steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {owned : Concrete.Block → Prop}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {S : Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (h : CallsReturnOwned program runtime function locals owned statement pending S w) :
    ∀ {memory : Memory.State}
      {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
      {temps : TempEnvironment (clightModel program runtime)}, S memory var temps →
      OwnedFrameMemory program runtime locals owned initialMemory memory var →
      ∃ finalMemory : Memory.State, initialMemory.PreservesBlocksOutside owned finalMemory ∧
        ∀ continuation : Continuation (clightModel program runtime),
          ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.executing function statement (pendingContinuation pending continuation) locals
              temps memory) traces
            (.returning w continuation.callContinuation finalMemory) := by
  induction h with
  | @tail statement pending S w h =>
    intro memory var temps hS frame
    obtain ⟨finalMemory, free⟩ :=
      frame.allocated.freeLocalsExists ((functionEntryLocalBlocksInjective program runtime) entry)
    refine ⟨finalMemory,
      frame.preserves.freeList (Memory.functionEntry_blocksOfLocalsFresh program runtime entry)
        free, fun continuation => ?_⟩
    have reaches := execStmt?_sound (entry := Clight1FunctionEntry program runtime)
      frame.evalVar _ _ (pendingContinuation pending continuation) _ (h memory var temps hS)
      finalMemory free
    rw [pendingContinuation_callContinuation] at reaches
    exact reaches
  | setTemp hvalue _ ih =>
    intro memory var temps hS frame
    obtain ⟨u, hu, hS'⟩ := hvalue memory var temps hS
    obtain ⟨finalMemory, preservation, restRun⟩ := ih hS' frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.setTemp (evalExpr?_sound (frame.evalVar _) hu)) steps⟩
  | @call result identifier callee args pending S S' w target hcall _ ih =>
    intro memory var temps hS frame
    obtain ⟨vs, v, callMemory, hargs, preservation, run, hS'⟩ := hcall memory var temps hS
    obtain ⟨finalMemory, finalPreservation, restRun⟩ := ih hS' (frame.preserved preservation)
    refine ⟨finalMemory, finalPreservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ :=
      run.resume function result locals temps (pendingContinuation pending continuation)
    obtain ⟨restTraces, restSteps⟩ := restRun continuation
    exact ⟨_, .cons (target.callStep (FunctionEntry1.localAbsent entry target.absent)
      (evalArgs?_sound (frame.evalVar temps) hargs)) <|
      steps.trans restSteps⟩
  | callFramed target hcall _ ih =>
    intro memory var temps hS frame
    obtain ⟨values, value, callMemory, hargs, preservation, ⟨callee⟩, hS'⟩ := hcall memory var temps hS
    obtain ⟨finalMemory, finalPreservation, restRun⟩ := ih hS' (frame.preserved preservation)
    refine ⟨finalMemory, finalPreservation, fun continuation => ?_⟩
    obtain ⟨_, rest⟩ := restRun continuation
    exact ⟨_, .cons (target.callStep (FunctionEntry1.localAbsent entry target.absent)
      (evalArgs?_sound (frame.evalVar temps) hargs)) ((callee.execute function _).trans rest)⟩
  | @external result identifier externalFunction argumentTypes resultType convention args
      pending S S' w target hcall _ ih =>
    intro memory var temps hS frame
    obtain ⟨vs, hargs, trace, callMemory, v, preservation, hexternal, hS'⟩ :=
      hcall memory var temps hS
    obtain ⟨finalMemory, finalPreservation, restRun⟩ := ih hS' (frame.preserved preservation)
    refine ⟨finalMemory, finalPreservation, fun continuation => ?_⟩
    obtain ⟨restTraces, restSteps⟩ := restRun continuation
    exact ⟨_, (target.callSteps (FunctionEntry1.localAbsent entry target.absent)
      (evalArgs?_sound (frame.evalVar temps) hargs) hexternal).trans restSteps⟩
  | next _ ih =>
    intro memory var temps hS frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih hS frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .skipSequence steps⟩
  | sequence _ ih =>
    intro memory var temps hS frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih hS frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .sequence steps⟩
  | label _ ih =>
    intro memory var temps hS frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih hS frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons .label steps⟩
  | @assign x t value pending S S' w hlocal byValue hassign _ ih =>
    intro memory var temps hS frame
    obtain ⟨u, v, hu, hcast, hS'⟩ := hassign memory var temps hS
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry hlocal
    have byValueT := byValueType_of_scalarTypeBEq byValue
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := v) byValueT lookup
    have casted := (byValueAssignment program runtime).castedAfterCast hcast
    obtain ⟨finalMemory, preservation, restRun⟩ :=
      ih (hS' block assigned lookup assignment)
        (frame.assignBy eq_of_scalarTypeBEq entry lookup byValueT casted assignment)
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.assign (.local lookup) (evalExpr?_sound (frame.evalVar temps) hu) hcast
      assignment) steps⟩
  | @assignDeclared x t value pending S S' w hlocal byValue hassign _ ih =>
    intro memory var temps hS frame
    obtain ⟨u, v, hu, hcast, hS'⟩ := hassign memory var temps hS
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry hlocal
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := v) byValue lookup
    have casted := (byValueAssignment program runtime).castedAfterCast hcast
    obtain ⟨finalMemory, preservation, restRun⟩ :=
      ih (hS' block assigned lookup assignment)
        (frame.assignBy Program.eq_of_declarationTypeBEq entry lookup byValue casted assignment)
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation
    exact ⟨_, .cons (.assign (.local lookup) (evalExpr?_sound (frame.evalVar temps) hu) hcast
      assignment) steps⟩
  | @ifThenElse condition thenBranch elseBranch pending S thenStates elseStates w hcondition _ _
      ihThen ihElse =>
    intro memory var temps hS frame
    obtain ⟨u, decision, hu, hbool, hbranch⟩ := hcondition memory var temps hS
    cases decision with
    | true =>
      obtain ⟨finalMemory, preservation, restRun⟩ := ihThen hbranch frame
      refine ⟨finalMemory, preservation, fun continuation => ?_⟩
      obtain ⟨traces, steps⟩ := restRun continuation
      exact ⟨_, .cons (.ifThenElse (evalExpr?_sound (frame.evalVar _) hu) hbool)
        steps⟩
    | false =>
      obtain ⟨finalMemory, preservation, restRun⟩ := ihElse hbranch frame
      refine ⟨finalMemory, preservation, fun continuation => ?_⟩
      obtain ⟨traces, steps⟩ := restRun continuation
      exact ⟨_, .cons (.ifThenElse (evalExpr?_sound (frame.evalVar _) hu) hbool)
        steps⟩
  | @switch discriminant cases pending S caseStates w hdiscriminant _ ih =>
    intro memory var temps hS frame
    obtain ⟨u, argument, hu, hargument, hcase⟩ := hdiscriminant memory var temps hS
    obtain ⟨finalMemory, preservation, caseRun⟩ := ih argument hcase frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := caseRun (.switch (pendingContinuation pending continuation))
    have outer : (Continuation.switch (pendingContinuation pending continuation)).callContinuation =
        continuation.callContinuation :=
      pendingContinuation_callContinuation pending continuation
    rw [outer] at steps
    exact ⟨_, .cons (.switch (evalExpr?_sound (frame.evalVar _) hu) hargument) steps⟩
  | @goto label pending S statement pending' w hfind _ ih =>
    intro memory var temps hS frame
    obtain ⟨finalMemory, preservation, restRun⟩ := ih hS frame
    refine ⟨finalMemory, preservation, fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := restRun continuation.callContinuation
    rw [Continuation.callContinuation_callContinuation] at steps
    have found : findLabel label function.body
        (pendingContinuation pending continuation).callContinuation =
          some (statement, pendingContinuation pending' continuation.callContinuation) := by
      rw [pendingContinuation_callContinuation]
      exact hfind _
    exact ⟨_, .cons (.goto found) steps⟩

/-- **The embedding of `CallsReturnFrom`, with its scope.** A statement that `CallsReturnFrom`
`w` from the states `S` `CallsReturnOwned` `w` from the same states at every owned set `owned`:
a memory that preserves every block of the calling memory preserves its blocks outside
`owned` (`PreservesExistingBlocks.outside`). -/
theorem CallsReturnFrom.callsReturnOwned {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} (owned : Concrete.Block → Prop)
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {S : Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (h : CallsReturnFrom program runtime function locals statement pending S w) :
    CallsReturnOwned program runtime function locals owned statement pending S w := by
  induction h with
  | tail h => exact .tail h
  | setTemp hvalue _ ih => exact .setTemp hvalue ih
  | call target hcall _ ih =>
    refine .call target (fun memory var temps hS => ?_) ih
    obtain ⟨vs, v, finalMemory, hargs, preservation, run, hS'⟩ := hcall memory var temps hS
    exact ⟨vs, v, finalMemory, hargs, preservation.outside owned, run, hS'⟩
  | external target hcall _ ih => exact .externalPreserving target hcall ih
  | next _ ih => exact .next ih
  | sequence _ ih => exact .sequence ih
  | label _ ih => exact .label ih
  | assign hlocal byValue hassign _ ih => exact .assign hlocal byValue hassign ih
  | assignDeclared hlocal byValue hassign _ ih => exact .assignDeclared hlocal byValue hassign ih
  | ifThenElse hcondition _ _ ihThen ihElse => exact .ifThenElse hcondition ihThen ihElse
  | switch hdiscriminant _ ih => exact .switch hdiscriminant ih
  | goto hfind _ ih => exact .goto hfind ih

/-- **Soundness of `CallsReturnFrom`.** In a frame of `function` entered by the Clight1 entry from
`initialMemory` into `locals`, a statement that `CallsReturnFrom` `w` from the states `S`,
followed by the statements `pending`, executed from a state of `S` whose memory is a frame memory
for its reader (`FrameMemory`), before `pending` and any continuation, returns `w` to the call
continuation of that continuation, in a memory that preserves the blocks of `initialMemory`
(`CallsReturnOwned.steps` at no owned block). -/
theorem CallsReturnFrom.steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {S : Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (h : CallsReturnFrom program runtime function locals statement pending S w) :
    ∀ {memory : Memory.State}
      {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
      {temps : TempEnvironment (clightModel program runtime)}, S memory var temps →
      FrameMemory program runtime locals initialMemory memory var →
      ∃ finalMemory : Memory.State, initialMemory.PreservesExistingBlocks finalMemory ∧
        ∀ continuation : Continuation (clightModel program runtime),
          ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.executing function statement (pendingContinuation pending continuation) locals
              temps memory) traces
            (.returning w continuation.callContinuation finalMemory) := by
  intro memory var temps hS frame
  obtain ⟨finalMemory, preservation, run⟩ :=
    (h.callsReturnOwned fun _ => False).steps entry hS (frame.toOwned _ fun _ inside => inside)
  exact ⟨finalMemory, preservation.preservesExistingBlocks fun _ _ inside => inside, run⟩

/-- A `CallsReturnFrom` derivation from no state, at every statement. -/
theorem CallsReturnFrom.ofFalse {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {locals : LocalEnvironment (clightModel program runtime)}
    (statement : Clight.Statement) (pending : List Clight.Statement)
    (w : (clightModel program runtime).Value) :
    CallsReturnFrom program runtime function locals statement pending (fun _ _ _ => False) w :=
  .tail fun _ _ _ h => h.elim

/-- **The embedding of `CallsReturn`, with its scope.** A statement that `CallsReturn` `w` at the
reader `var` and the temporaries `temps` (each premise for every memory) `CallsReturnFrom` `w`
from the states with that reader and those temporaries, at every memory, in a frame with every
local variables `locals`. -/
theorem CallsReturn.callsReturnFrom {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    (locals : LocalEnvironment (clightModel program runtime))
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value}
    (h : CallsReturn program runtime function var statement pending temps w) :
    CallsReturnFrom program runtime function locals statement pending
      (fun _ var' temps' => var' = var ∧ temps' = temps) w := by
  induction h with
  | tail h =>
    exact .tail fun memory _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; exact h memory
  | setTemp hvalue _ ih =>
    exact .setTemp (fun memory _ _ hS => by
      obtain ⟨rfl, rfl⟩ := hS; exact ⟨_, hvalue memory, rfl, rfl⟩) ih
  | call target hargs hcallee _ ih =>
    refine .call target (fun memory _ _ hS => ?_) ih
    obtain ⟨rfl, rfl⟩ := hS
    obtain ⟨finalMemory, preservation, run⟩ := hcallee.callReturnsFrom memory
    exact ⟨_, _, finalMemory, hargs memory, preservation, run, rfl, rfl⟩
  | external target hargs hcall _ ih =>
    refine .external target (fun memory _ _ hS => ?_) ih
    obtain ⟨rfl, rfl⟩ := hS
    obtain ⟨trace, callMemory, preservation, hexternal⟩ := hcall memory
    exact ⟨_, hargs memory, trace, callMemory, _, preservation, hexternal, rfl, rfl⟩
  | next _ ih => exact .next ih
  | sequence _ ih => exact .sequence ih
  | label _ ih => exact .label ih
  | assign hlocal byValue hvalue hcast _ ih =>
    refine .assign hlocal byValue (fun memory _ _ hS => ?_) ih
    obtain ⟨rfl, rfl⟩ := hS
    exact ⟨_, _, hvalue memory, hcast memory, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | assignDeclared hlocal byValue hvalue hcast _ ih =>
    refine .assignDeclared hlocal byValue (fun memory _ _ hS => ?_) ih
    obtain ⟨rfl, rfl⟩ := hS
    exact ⟨_, _, hvalue memory, hcast memory, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | @ifThenElse var condition thenBranch elseBranch pending temps u decision w hcondition hbool _
      ih =>
    cases decision with
    | true =>
      exact .ifThenElse (thenStates := fun _ var' temps' => var' = var ∧ temps' = temps)
        (elseStates := fun _ _ _ => False)
        (fun memory _ _ hS => by
          obtain ⟨rfl, rfl⟩ := hS; exact ⟨u, true, hcondition memory, hbool memory, rfl, rfl⟩)
        ih (.ofFalse _ _ _)
    | false =>
      exact .ifThenElse (thenStates := fun _ _ _ => False)
        (elseStates := fun _ var' temps' => var' = var ∧ temps' = temps)
        (fun memory _ _ hS => by
          obtain ⟨rfl, rfl⟩ := hS; exact ⟨u, false, hcondition memory, hbool memory, rfl, rfl⟩)
        (.ofFalse _ _ _) ih
  | @switch var discriminant cases pending temps u argument w hdiscriminant hargument _ ih =>
    refine .switch
      (caseStates := fun a _ var' temps' => a = argument ∧ var' = var ∧ temps' = temps)
      (fun memory _ _ hS => by
        obtain ⟨rfl, rfl⟩ := hS
        exact ⟨u, argument, hdiscriminant memory, hargument, rfl, rfl, rfl⟩)
      (fun a => ?_)
    by_cases ha : a = argument
    · subst ha
      have : (fun (_ : Memory.State) var' temps' => a = a ∧ var' = var ∧ temps' = temps) =
          (fun _ var' temps' => var' = var ∧ temps' = temps) := by
        funext _ _ _; simp
      rw [this]; exact ih
    · have : (fun (_ : Memory.State) var' temps' => a = argument ∧ var' = var ∧ temps' = temps) =
          (fun _ _ _ => False) := by
        funext _ _ _; simp [ha]
      rw [this]; exact .ofFalse _ _ _
  | goto hfind _ ih => exact .goto hfind ih

/-- **Bodies that call functions, from a set of states.** Let the parameter and local variable
names of `function` be duplicate-free, its parameters have by-value types and be as many as
`arguments`, and `arguments` be canonical for the parameter types. Let every value that the reader
`var` reads at `x` and `t` be the argument of the parameter `x` of type `t`
(`ParameterValueMember`). When, after every Clight1 entry of `function` on `arguments` into
`locals` with the temporaries `entryTemps` and the memory `bodyMemory`, the body `CallsReturnFrom`
`w` with no pending statement from some predicate that holds of `bodyMemory`, `var` and
`entryTemps`, the call of `function` on `arguments` `Computes` `w`. -/
theorem computes_of_callsReturnFrom {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments)
    (body : ∀ {initialMemory locals entryTemps bodyMemory},
      FunctionEntry1 (clightModel program runtime) (allocator program runtime) function arguments
        initialMemory locals entryTemps bodyMemory →
      ∃ S : Memory.State →
          (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
            TempEnvironment (clightModel program runtime) → Prop,
        S bodyMemory var entryTemps ∧
          CallsReturnFrom program runtime function locals function.body [] S w) :
    Computes program runtime function arguments w := by
  intro initialMemory
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments initialMemory namesNodup byValue
      length_eq
  obtain ⟨S, hS, derivation⟩ := body entry
  obtain ⟨finalMemory, preservation, run⟩ :=
    derivation.steps entry hS (.ofFunctionEntry entry byValue casted reads)
  refine ⟨finalMemory, preservation, fun continuation => ?_⟩
  obtain ⟨traces, steps⟩ := run continuation
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

end CertiLean.Runtime.Header.Inline
