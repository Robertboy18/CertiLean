/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.CallSitePap
import CertiLean.Simulation.Concrete.UnsignedToNat

/-!
# Owned-call steps at a fixed reader and fixed temporaries

The constructors of `CallsReturnOwned` (`Runtime.Header.Inline.CallSiteFrom`) take predicates of
the states (memory, reader of the variables, temporaries). A body whose values the arguments
compute, such as the root of a `decide` goal of the closure class and the receiver it hands its
closure to, runs from states with a known reader and known temporaries and a memory of which only
an invariant is known (the closure object of the closure block, `ClosureObject`). This module
states the steps of such a body from the states `InvariantStates P var temps`, each premise on the
values for every memory, as the premises of `CallsReturn` (`Runtime.Header.Inline.CallSite`) are:

* `CallsReturnOwned.weaken`: a derivation from the states `S` is one from every smaller set of
  states.
* `setTempAt`, `callAt` (an internal callee that `Computes`, at an invariant that every memory
  preserving the existing blocks keeps), `ifThenElseAt` (the untaken branch from no state).
* `ClosureObject.increment` and `ClosureObject.release`: the count of a closure object after the
  `lean_inc_ref` and the `lean_dec_ref` of a shared count.
* `incRefAt`: `lean_inc_ref` on an owned closure block. The shared and the exclusive
  `lean_apply_1` on an owned closure (`applySharedAt`, `applyExclusiveAt` with no fixed argument)
  are in `Runtime.Header.Inline.CallSiteFixed`.
* `Concrete.Runtime.Interface.quiet runtime`: `runtime` with only its external calls of the empty
  trace. `Concrete.Steps.ofQuiet`: a finite execution of `clightModel program runtime.quiet` is an
  execution of `clightModel program runtime` whose traces are all empty
  (`ClightSemantics.Steps.traces_empty_of_quiet`), the premise of the callee run of the
  application rules. `IsScalarRuntimeLayer.Includes.tagged` and
  `RefCountRuntimeLayer.Includes.taggedDec`: `lean_is_scalar` and `lean_dec` on a tagged word at
  every runtime that includes them, and `quietTagged`, `quietTaggedDec` at its quiet runtime.
* `allocationAt` and `passClosureAt`: `lean_alloc_closure(code, arity, 0)` from the memory
  `start` into the closure object of count 1, and the call of an internal function that receives
  the closure block, whose body runs from the closure object at every owned set that contains the
  block and at every local environment whose blocks are not the closure block.
* `ClosureObject.assignOther`, `InvariantStates.assign` and `closureObject_keepAssign`: the
  assignment of a local variable, which keeps the closure object when the local is not the closure
  block (`local_ne_of_le_nextBlock` for every block at or above the frontier of the entry memory,
  `local_ne_nextBlock_of_functionEntry` for the closure that a root allocates).
-/

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The states of the reader `var` and the temporaries `temps` whose memory satisfies `P`. -/
abbrev InvariantStates {V T : Type} (P : Memory.State → Prop) (var : V) (temps : T) :
    Memory.State → V → T → Prop :=
  fun memory var' temps' => P memory ∧ var' = var ∧ temps' = temps

/-- **A derivation from fewer states.** A statement that `CallsReturnOwned` `w` from the states
`S` returns `w` from every set `T` of states inside `S`: each premise of a constructor on the
states `S` holds on the states `T`. -/
theorem CallsReturnOwned.weaken {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {locals : LocalEnvironment (clightModel program runtime)}
    {owned : Concrete.Block → Prop} {statement : Clight.Statement}
    {pending : List Clight.Statement}
    {S : Memory.State → (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (h : CallsReturnOwned program runtime function locals owned statement pending S w) :
    ∀ {T : Memory.State →
        (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
          TempEnvironment (clightModel program runtime) → Prop},
      (∀ memory var temps, T memory var temps → S memory var temps) →
      CallsReturnOwned program runtime function locals owned statement pending T w := by
  induction h with
  | tail h => exact fun sub => .tail fun m v t hT => h m v t (sub m v t hT)
  | setTemp hvalue hrest _ =>
    exact fun sub => .setTemp (fun m v t hT => hvalue m v t (sub m v t hT)) hrest
  | call target hcall hrest _ =>
    exact fun sub => .call target (fun m v t hT => hcall m v t (sub m v t hT)) hrest
  | callFramed target hcall hrest _ =>
    exact fun sub => .callFramed target (fun memory var temps hT =>
      hcall memory var temps (sub memory var temps hT)) hrest
  | external target hcall hrest _ =>
    exact fun sub => .external target (fun m v t hT => hcall m v t (sub m v t hT)) hrest
  | next _ ih => exact fun sub => .next (ih sub)
  | sequence _ ih => exact fun sub => .sequence (ih sub)
  | label _ ih => exact fun sub => .label (ih sub)
  | assign hlocal byValue hassign hrest _ =>
    exact fun sub => .assign hlocal byValue (fun m v t hT => hassign m v t (sub m v t hT)) hrest
  | assignDeclared hlocal byValue hassign hrest _ =>
    exact fun sub =>
      .assignDeclared hlocal byValue (fun m v t hT => hassign m v t (sub m v t hT)) hrest
  | ifThenElse hcondition hthen helse _ _ =>
    exact fun sub => .ifThenElse (fun m v t hT => hcondition m v t (sub m v t hT)) hthen helse
  | switch hdiscriminant hcase _ =>
    exact fun sub => .switch (fun m v t hT => hdiscriminant m v t (sub m v t hT)) hcase
  | goto hfind _ ih => exact fun sub => .goto hfind (ih sub)

/-- A temporary set to a value `u` that the expression has at every memory. -/
theorem CallsReturnOwned.setTempAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {P : Memory.State → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {x : Clight.Ident}
    {value : Clight.Expr} {pending : List Clight.Statement}
    {u w : (clightModel program runtime).Value}
    (hvalue : ∀ memory,
      evalExpr? (clightModel program runtime) var temps memory value = some u)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates P var (temps.set x u)) w) :
    CallsReturnOwned program runtime function locals owned (.setTemp x value) pending
      (InvariantStates P var temps) w :=
  .setTemp (fun memory _ _ hS => by
    obtain ⟨hP, rfl, rfl⟩ := hS
    exact ⟨u, hvalue memory, hP, rfl, rfl⟩) hrest

/-- The call of an internal function `callee` on arguments that have the values `vs` at every
memory, which `Computes` `v`, at an invariant `P` that every memory preserving the existing
blocks keeps. -/
theorem CallsReturnOwned.callAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function callee : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {P : Memory.State → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result identifier : Clight.Ident}
    {args : List Clight.Expr} {pending : List Clight.Statement}
    {vs : List (clightModel program runtime).Value} {v w : (clightModel program runtime).Value}
    (target : CallTarget program function identifier callee)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      (callee.parameters.map Prod.snd) = some vs)
    (hcallee : Computes program runtime callee vs v)
    (stable : ∀ memory later, P memory → memory.PreservesExistingBlocks later → P later)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates P var (temps.set result v)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
      pending (InvariantStates P var temps) w :=
  .call target (fun memory _ _ hS => by
    obtain ⟨hP, rfl, rfl⟩ := hS
    obtain ⟨finalMemory, preservation, run⟩ := hcallee.callReturnsFrom memory
    exact ⟨vs, v, finalMemory, hargs memory, preservation.outside owned, run,
      stable _ _ hP preservation, rfl, rfl⟩) hrest

/-- A statement whose outcome is `.returned w` at every memory: the tail of the derivation. -/
theorem CallsReturnOwned.tailAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {P : Memory.State → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {statement : Clight.Statement}
    {pending : List Clight.Statement} {w : (clightModel program runtime).Value}
    (h : ∀ memory, execStmt? (clightModel program runtime) var function.returnType memory
      statement temps = some (.returned w)) :
    CallsReturnOwned program runtime function locals owned statement pending
      (InvariantStates P var temps) w :=
  .tail fun memory _ _ hS => by
    obtain ⟨_, rfl, rfl⟩ := hS
    exact h memory

/-- **The block of an internal function of the program.** An internal function `function` that
`program` defines at `identifier`, in a program whose definition names are distinct, is found at
the block of the symbol `identifier`, at the zero offset, at every runtime interface (the code
pointer `(void*)(identifier)` of a closure, read by `withCodePointers`). -/
theorem exists_codeBlock_of_member {program : CheckedProgram}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) {identifier : Clight.Ident}
    {function : Clight.Function}
    (member : (identifier, .function (.internal function)) ∈ program.input.definitions)
    (runtime : Concrete.Runtime.Interface) :
    ∃ block : Concrete.Block, (clightModel program runtime).findSymbol identifier = some block ∧
      ∀ base : Concrete.Runtime.Interface,
        (clightModel program base).findFunction (.pointer block Offset.zero) =
          some (.internal function) := by
  let resolution := ((Laws.globalEnvironmentAtEveryMemory program runtime).atMemory
    Memory.empty).functionDefinitionResolution namesNodup identifier (.internal function) member
  refine ⟨resolution.block, resolution.symbol, fun base => ?_⟩
  let laws := (Laws.globalEnvironmentAtEveryMemory program base).atMemory Memory.empty
  let other := laws.functionDefinitionResolution namesNodup identifier (.internal function) member
  have symbols : (clightModel program base).findSymbol identifier =
      (clightModel program runtime).findSymbol identifier := rfl
  have same : other.block = resolution.block := by
    have h := other.symbol
    rw [symbols, resolution.symbol] at h
    exact (Option.some.inj h).symm
  have found := (laws.findFunctionAtZero other.block).trans other.functionPointer
  rw [same] at found
  exact found

/-- A branch whose condition has, at every memory, the value `u` of truth value `decision`: the
taken branch runs from the same states, the other from no state. -/
theorem CallsReturnOwned.ifThenElseAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {P : Memory.State → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)}
    {condition : Clight.Expr} {thenBranch elseBranch : Clight.Statement}
    {pending : List Clight.Statement} {u w : (clightModel program runtime).Value}
    (decision : Bool)
    (hcondition : ∀ memory,
      evalExpr? (clightModel program runtime) var temps memory condition = some u)
    (hbool : ∀ memory,
      (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
    (hbranch : CallsReturnOwned program runtime function locals owned
      (if decision then thenBranch else elseBranch) pending (InvariantStates P var temps) w) :
    CallsReturnOwned program runtime function locals owned
      (.ifThenElse condition thenBranch elseBranch) pending (InvariantStates P var temps) w := by
  cases decision with
  | true =>
    exact .ifThenElse (thenStates := InvariantStates P var temps)
      (elseStates := fun _ _ _ => False)
      (fun memory _ _ hS => by
        obtain ⟨hP, rfl, rfl⟩ := hS
        exact ⟨u, true, hcondition memory, hbool memory, hP, rfl, rfl⟩)
      hbranch (.tail fun _ _ _ h => h.elim)
  | false =>
    exact .ifThenElse (thenStates := fun _ _ _ => False)
      (elseStates := InvariantStates P var temps)
      (fun memory _ _ hS => by
        obtain ⟨hP, rfl, rfl⟩ := hS
        exact ⟨u, false, hcondition memory, hbool memory, hP, rfl, rfl⟩)
      (.tail fun _ _ _ h => h.elim) hbranch

end CertiLean.Runtime.Header.Inline

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime

variable {memory : Memory.State} {block : Block} {count : UInt32} {code : Value} {arity : Nat}
  {values : List Value}

/-- **The closure object after `lean_inc_ref`.** The increment of the count word by 1
(`RefCountRuntimeLayer.IncrementMemory`) keeps the closure object, at the count `count'` of
`RcModel.incRefN count 1` (`RcModel.incRefN_ofNat`): a store of the new count, or the same
memory when the count does not change. -/
theorem increment (object : ClosureObject memory block count code arity values)
    {later : Memory.State} {count' : UInt32}
    (next : (if RcModel.isSt count.toInt32 then count.toInt32 + (1 : UInt32).toInt32
      else if count.toInt32.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 then
        count.toInt32 - (1 : UInt32).toInt32
      else count.toInt32).toUInt32 = count')
    (increment : RefCountRuntimeLayer.IncrementMemory memory block 1 later) :
    ClosureObject later block count' code arity values := by
  obtain ⟨rc, countAt, effect⟩ := increment
  have read : DecRef.CountAt memory block Offset.zero count.toInt32 := object.countRead
  cases read.unique countAt
  rw [RcModel.incRefN_ofNat _ (k := 1) (by decide)] at effect
  rcases effect with stored | ⟨same, rfl⟩
  · rw [next] at stored
    exact object.storeCount stored
  · rw [same] at next
    subst next
    exact object

/-- **The closure object after the `lean_dec_ref` of a shared count.** At a count above 1 the
release of an owned closure block stores the count minus 1 (`DecRefRuntimeLayer.Release.decrement`),
preserves the blocks outside the owned set and keeps the closure object at the new count. -/
theorem release (object : ClosureObject memory block count code arity values)
    {owned : Block → Prop} (inside : owned block) (above : ¬ count.toInt32 ≤ 1)
    {count' : UInt32} (next : (count.toInt32 - 1).toUInt32 = count') :
    ∃ exitMemory, DecRefRuntimeLayer.Release memory block exitMemory ∧
      memory.PreservesBlocksOutside owned exitMemory ∧
      ClosureObject exitMemory block count' code arity values := by
  obtain ⟨stored, store⟩ := Memory.State.store_exists_of_validAccess memory .int32 block 0
    (.int count') object.countWritable
  subst next
  have read : DecRef.CountAt memory block Offset.zero count.toInt32 := object.countRead
  exact ⟨stored, .decrement read above store,
    (Memory.State.PreservesBlocksOutside.refl owned memory).store (.inr inside) store,
    object.storeCount store⟩

/-- **The closure object after an assignment to another block.** A Clight assignment
(`Memory.assign`) to a block other than the closure block keeps the closure object: the memory
after it agrees with the memory before it at the closure block
(`Memory.assignLocation_agreesAt_of_ne`) and has the same frontier
(`Memory.nextBlock_assignLocation`). -/
theorem assignOther (object : ClosureObject memory block count code arity values)
    {composites : CompositeEnvironment} {type : Clight.CType} {assignedBlock : Block}
    {offset : Offset} {bitfield : Bitfield} {value : Value} {assigned : Memory.State}
    (different : block ≠ assignedBlock)
    (assignment : Memory.assign composites type memory assignedBlock offset bitfield value
      assigned) :
    ClosureObject assigned block count code arity values :=
  object.ofAgreesAt (Memory.assignLocation_agreesAt_of_ne different assignment) (by
    delta Memory.State.validBlock
    rw [Memory.nextBlock_assignLocation assignment]
    exact object.valid)

/-- NON-VACUITY of the count premises of `increment` and `release`: `lean_inc_ref` takes the
count 1 of a fresh closure to 2, which is above 1, and its release takes it back to 1. -/
example : (if RcModel.isSt (1 : UInt32).toInt32 then (1 : UInt32).toInt32 + (1 : UInt32).toInt32
      else if (1 : UInt32).toInt32.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 then
        (1 : UInt32).toInt32 - (1 : UInt32).toInt32
      else (1 : UInt32).toInt32).toUInt32 = 2 ∧
    ¬ (2 : UInt32).toInt32 ≤ 1 ∧ ((2 : UInt32).toInt32 - 1).toUInt32 = 1 := by
  decide

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureObject

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

variable {model : Model} {functionEntry : FunctionEntry model}

/-- In a model whose every external call has the empty trace, every step has the empty trace:
the steps from a state that calls no external function and executes no builtin have it
(`Step.trace_eq_emptyTrace`), and the steps of an external call and of a builtin have the trace
of an external call of the model. -/
theorem Step.trace_eq_emptyTrace_of_quiet
    (quiet : ∀ external arguments memory trace result memory',
      model.externalCall external arguments memory trace result memory' →
        trace = model.emptyTrace)
    {source target : State model} {trace : model.Trace}
    (step : Step model functionEntry source trace target) : trace = model.emptyTrace := by
  cases step
  all_goals first
    | rfl
    | (rename_i hexternal; exact quiet _ _ _ _ _ _ hexternal)

/-- In a model whose every external call has the empty trace, every trace of a finite execution
is the empty trace. -/
theorem Steps.traces_empty_of_quiet
    (quiet : ∀ external arguments memory trace result memory',
      model.externalCall external arguments memory trace result memory' →
        trace = model.emptyTrace)
    {source target : State model} {traces : List model.Trace}
    (steps : Steps model functionEntry source traces target) :
    ∀ trace ∈ traces, trace = model.emptyTrace := by
  induction steps with
  | refl => exact fun _ h => nomatch h
  | cons hstep _ ih =>
    intro trace h
    rcases List.mem_cons.1 h with rfl | h
    · exact hstep.trace_eq_emptyTrace_of_quiet quiet
    · exact ih trace h

end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `runtime` with only its external calls of the empty trace: the traces of `runtime`, and the
external calls of `runtime` whose trace is `runtime.emptyTrace`. -/
def Runtime.Interface.quiet (runtime : Runtime.Interface) : Runtime.Interface :=
  runtime.withExternalCall fun external arguments memory trace result memory' =>
    runtime.externalCall external arguments memory trace result memory' ∧
      trace = runtime.emptyTrace

/-- **The runs of the quiet runtime are runs of the runtime with empty traces.** A finite
execution of `clightModel program runtime.quiet` is, with the global environment of the program
and the external calls of `runtime`, an execution of `clightModel program runtime`
(`Steps.ofRuntimeExtension`), and each of its traces is the empty trace, since every external
call of the quiet runtime has it (`ClightSemantics.Steps.traces_empty_of_quiet`). -/
theorem Steps.ofQuiet {program : CheckedProgram} {runtime : Runtime.Interface}
    {source target : ClightSemantics.State (clightModel program runtime.quiet)}
    {traces : List runtime.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program runtime.quiet)
        (Laws.Clight1FunctionEntry program runtime.quiet) source traces target) :
    ClightSemantics.Steps (clightModel program runtime)
        (Laws.Clight1FunctionEntry program runtime)
        (source.withGlobals
          (clightGlobals program runtime.quiet program.input runtime.externalCall))
        traces
        (target.withGlobals
          (clightGlobals program runtime.quiet program.input runtime.externalCall)) ∧
      ∀ trace ∈ traces, trace = runtime.emptyTrace :=
  ⟨Steps.ofRuntimeExtension (base := runtime.quiet) (externalCall := runtime.externalCall)
      (fun h => h.1) steps,
    ClightSemantics.Steps.traces_empty_of_quiet (model := clightModel program runtime.quiet)
      (fun _ _ _ _ _ _ h => h.2) steps⟩

/-- **`lean_is_scalar` on a tagged word.** At every runtime that includes the adapted
`lean_is_scalar`, its call on an odd word can return `1` from every memory, with some trace, to
some memory that preserves the existing blocks (`IsScalarRuntimeLayer.Call.tagged`). -/
theorem Runtime.IsScalarRuntimeLayer.Includes.tagged {program : CheckedProgram}
    {runtime : Runtime.Interface} (includes : IsScalarRuntimeLayer.Includes runtime)
    {word : UInt64} (odd : word % 2 = 1) (memory : Memory.State) :
    ∃ trace callMemory, memory.PreservesExistingBlocks callMemory ∧
      (clightModel program runtime).externalCall AdaptedHeader.isScalar [.long word]
        memory trace (.int (UInt32.ofNat 1)) callMemory :=
  ⟨_, memory, .refl memory, includes.call (.tagged odd)⟩

/-- **`lean_dec` on a tagged word.** At every runtime that includes the reference-count calls, the
call of `lean_dec` on an odd word can return from every memory, with some trace, to some memory
that preserves the existing blocks (`RefCountRuntimeLayer.Call.taggedDec`). -/
theorem Runtime.RefCountRuntimeLayer.Includes.taggedDec {program : CheckedProgram}
    {runtime : Runtime.Interface} (includes : RefCountRuntimeLayer.Includes runtime)
    {word : UInt64} (odd : word % 2 = 1) (memory : Memory.State) :
    ∃ trace callMemory, memory.PreservesExistingBlocks callMemory ∧
      (clightModel program runtime).externalCall
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec") [.long word]
        memory trace .undefined callMemory :=
  ⟨_, memory, .refl memory, includes.call (.taggedDec odd)⟩

/-- **`lean_is_scalar` on a tagged word at the quiet runtime.** At the quiet runtime of every
runtime with the adapted `lean_is_scalar`, its call on an odd word can return `1` with the empty
trace from every memory to some memory that preserves the existing blocks (`Call.tagged`). -/
theorem Runtime.IsScalarRuntimeLayer.Includes.quietTagged {program : CheckedProgram}
    {runtime : Runtime.Interface} (includes : IsScalarRuntimeLayer.Includes runtime)
    {word : UInt64} (odd : word % 2 = 1) (memory : Memory.State) :
    ∃ trace callMemory, memory.PreservesExistingBlocks callMemory ∧
      (clightModel program runtime.quiet).externalCall AdaptedHeader.isScalar [.long word]
        memory trace (.int (UInt32.ofNat 1)) callMemory :=
  ⟨_, memory, .refl memory, includes.call (.tagged odd), rfl⟩

/-- **`lean_dec` on a tagged word at the quiet runtime.** At the quiet runtime of every runtime
that includes the reference-count calls, the call of `lean_dec` on an odd word can return with the
empty trace from every memory to a memory that preserves the existing blocks (`Call.taggedDec`). -/
theorem Runtime.RefCountRuntimeLayer.Includes.quietTaggedDec {program : CheckedProgram}
    {runtime : Runtime.Interface} (includes : RefCountRuntimeLayer.Includes runtime)
    {word : UInt64} (odd : word % 2 = 1) (memory : Memory.State) :
    ∃ trace callMemory, memory.PreservesExistingBlocks callMemory ∧
      (clightModel program runtime.quiet).externalCall
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec") [.long word]
        memory trace .undefined callMemory :=
  ⟨_, memory, .refl memory, includes.call (.taggedDec odd), rfl⟩

end CertiLean.CompCert.V318.Concrete

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime

/-- **`lean_inc_ref` on an owned closure block**, from the closure object of count `count` to the
closure object of the incremented count `count'` (`ClosureObject.increment`). -/
theorem CallsReturnOwned.incRefAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {external : Clight.ExternalFunction}
    {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {w : (clightModel program runtime).Value}
    {block : Concrete.Block} {count count' : UInt32} {code : Concrete.Value} {arity : Nat}
    {values : List Concrete.Value}
    (includes : Concrete.Runtime.RefCountRuntimeLayer.Includes runtime)
    (external_eq :
      external = Concrete.Runtime.RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
          "lean_inc" ∨
        external = Concrete.Runtime.RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
          "lean_inc_ref")
    (target : ExternalTarget program function identifier external argumentTypes resultType
      convention)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      argumentTypes = some [.pointer block Concrete.Offset.zero])
    (inside : owned block)
    (next : (if RcModel.isSt count.toInt32 then count.toInt32 + (1 : UInt32).toInt32
      else if count.toInt32.toUInt32 > RcModel.LEAN_RC_STICKY.toUInt32 then
        count.toInt32 - (1 : UInt32).toInt32
      else count.toInt32).toUInt32 = count')
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (fun memory => ClosureObject memory block count' code arity values) var
        (setOptionalTemp result .undefined temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (fun memory => ClosureObject memory block count code arity values)
        var temps) w :=
  .incRef includes external_eq target (fun memory _ _ hS => by
    obtain ⟨object, rfl, rfl⟩ := hS
    exact ⟨block, count.toInt32, hargs memory, inside,
      (object.countRead : DecRef.CountAt memory block Offset.zero count.toInt32),
      object.countWritable,
      fun _ increment => ⟨object.increment next increment, rfl, rfl⟩⟩) hrest

/-- **`lean_alloc_closure(code, arity, 0)` from the memory `start`**: the memory after it is the
closure object of count 1 with no fixed argument on the fresh block `start.nextBlock`
(`ClosureInitialization.closureObject`: with no fixed argument the closure under construction is
already the object), and the result is the pointer to that block. -/
theorem CallsReturnOwned.allocationAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement} {w : (clightModel program runtime).Value}
    {start : Memory.State} {functionBlock : Concrete.Block} {functionOffset : Concrete.Offset}
    {arity : Nat}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (arityPositive : 0 < arity) (arityFit : arity < UInt32.size)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      argumentTypes = some [.pointer functionBlock functionOffset, constructorNaturalValue arity,
        constructorNaturalValue 0])
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (fun memory => ClosureObject memory start.nextBlock 1
        (.pointer functionBlock functionOffset) arity []) var
        (setOptionalTemp result (.pointer start.nextBlock Concrete.Offset.zero) temps)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending (InvariantStates (· = start) var temps) w :=
  .allocation includes target arityPositive arityPositive arityFit (fun memory _ _ hS => by
    obtain ⟨rfl, rfl, rfl⟩ := hS
    exact ⟨_, hargs memory, fun _ initialization =>
      ⟨initialization.closureObject (values := []) (fun _ member => nomatch member), rfl, rfl⟩⟩)
    hrest

/-- **The call that hands the closure block over.** From the closure object of the count `count`
on the block `block`, which the caller owns, the call of an internal function `callee` on
arguments of values `vs` (at every memory), with the reader of its parameters, whose body returns
`v` from the closure object at every owned set that contains the block and at every local
environment whose blocks are not the closure block, returns `v`: the callee may write into or
free the closure block (`CallsReturnOwned.callPassing` with the passed set of the closure block),
and its locals are fresh blocks (`functionEntry_localFresh`). -/
theorem CallsReturnOwned.passClosureAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function callee : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {result identifier : Clight.Ident}
    {args : List Clight.Expr} {pending : List Clight.Statement}
    {vs : List (clightModel program runtime).Value} {v w : (clightModel program runtime).Value}
    {block : Concrete.Block} {count : UInt32} {code : Concrete.Value} {arity : Nat}
    {values : List Concrete.Value}
    (target : CallTarget program function identifier callee)
    (namesNodup : ((callee.parameters ++ callee.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ callee.parameters, ClightSemantics.ByValueType parameter.2)
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
      (callee.parameters.map Prod.snd) = some vs)
    (length_eq : callee.parameters.length = vs.length)
    (casted : ParametersCasted (clightModel program runtime) callee.parameters vs)
    (inside : owned block)
    (body : ∀ {calleeLocals : LocalEnvironment (clightModel program runtime)}
      {entryTemps : TempEnvironment (clightModel program runtime)}
      {calleeOwned : Concrete.Block → Prop}, calleeOwned block →
      (∀ {y : Clight.Ident} {b : Concrete.Block} {s : Clight.CType},
        calleeLocals y = some (b, s) → b ≠ block) →
      CallsReturnOwned program runtime callee calleeLocals calleeOwned callee.body []
        (InvariantStates (fun memory => ClosureObject memory block count code arity values)
          (declaredParameterValue? callee.parameters vs) entryTemps) v)
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending
      (InvariantStates (fun _ => True) var (temps.set result v)) w) :
    CallsReturnOwned program runtime function locals owned
      (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
      pending (InvariantStates (fun memory => ClosureObject memory block count code arity values)
        var temps) w :=
  .callPassing target namesNodup byValue (fun memory _ _ hS => by
    obtain ⟨object, rfl, rfl⟩ := hS
    refine ⟨vs, fun b => b = block, declaredParameterValue? callee.parameters vs,
      v, hargs memory, length_eq, casted, member_of_declaredParameterValue?,
      fun _ passed => by subst passed; exact ⟨inside, object.valid⟩,
      fun entry => ⟨_, ⟨object.preserved
        (Memory.functionEntry_preservesExistingBlocks program runtime entry), rfl, rfl⟩,
        body (Or.inl rfl) fun lookup same =>
          functionEntry_localFresh entry lookup (by rw [same]; exact object.valid)⟩,
      fun _ _ => ⟨trivial, rfl, rfl⟩⟩) hrest

/-- **The locals of a frame are below every later frontier.** After a Clight1 function entry into
the memory `bodyMemory`, every block of a local is valid in `bodyMemory`
(`LocalAllocationInvariant.blockValid`), so none is a block at or above the frontier of
`bodyMemory`, such as the closure block of an allocation after calls and assignments. -/
theorem local_ne_of_le_nextBlock {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals temps bodyMemory)
    {block : Concrete.Block} (le : bodyMemory.nextBlock.toNat ≤ block.toNat) :
    ∀ {y : Clight.Ident} {b : Concrete.Block} {s : Clight.CType},
      locals y = some (b, s) → b ≠ block := by
  intro _ _ _ lookup same
  have valid := (Memory.functionEntry_localAllocationInvariant program runtime entry).blockValid
    lookup
  rw [same] at valid
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le valid le)

/-- **The locals of a frame are not the frontier block of its entry memory.** After a Clight1
function entry into the memory `bodyMemory`, no block of a local is `bodyMemory.nextBlock`, the
block of the next allocation, such as the closure of a root (`local_ne_of_le_nextBlock` at the
frontier itself). -/
theorem local_ne_nextBlock_of_functionEntry {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {temps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals temps bodyMemory) :
    ∀ {y : Clight.Ident} {b : Concrete.Block} {s : Clight.CType},
      locals y = some (b, s) → b ≠ bodyMemory.nextBlock :=
  local_ne_of_le_nextBlock entry (Nat.le_refl _)

/-- **One assignment step for both readers.** The premise `hassign` of
`CallsReturnOwned.assign` and `CallsReturnOwned.assignDeclared` at the states
`InvariantStates P var temps`: the value `v`, the cast to the type `t` of the value `u` of `value`
(at every memory), assigned to the local variable `x`, leads from the states of `P` to those of `P'`
(`hkeep`, for every memory and every block of `x`), with the reader `update var x t v`
(`setVariable` for a scalar, `setDeclaredVariable` for a by-value type). -/
theorem InvariantStates.assign {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)}
    {P P' : Memory.State → Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {temps : TempEnvironment (clightModel program runtime)} {x : Clight.Ident}
    {t : Clight.CType} {value : Clight.Expr} {u v : (clightModel program runtime).Value}
    (update : (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Ident → Clight.CType → (clightModel program runtime).Value →
      Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (hvalue : ∀ memory,
      evalExpr? (clightModel program runtime) var temps memory value = some u)
    (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
    (hkeep : ∀ memory block assigned, P memory → locals x = some (block, t) →
      (clightModel program runtime).assign t memory block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
        assigned → P' assigned) :
    ∀ memory var' temps', InvariantStates P var temps memory var' temps' → ∃ u' v',
      evalExpr? (clightModel program runtime) var' temps' memory value = some u' ∧
      (clightModel program runtime).cast u' value.typeOf t memory = some v' ∧
      ∀ block assigned, locals x = some (block, t) →
        (clightModel program runtime).assign t memory block
          (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v'
          assigned →
        InvariantStates P' (update var x t v) temps assigned (update var' x t v') temps' :=
  fun memory _ _ hS => by
    obtain ⟨hP, rfl, rfl⟩ := hS
    exact ⟨u, v, hvalue memory, hcast memory, fun block assigned lookup assignment =>
      ⟨hkeep memory block assigned hP lookup assignment, rfl, rfl⟩⟩

/-- The premise `hkeep` of `InvariantStates.assign` at the closure object of `block`,
when no local of the frame is that block (`distinct`): the assignment writes another block
(`ClosureObject.assignOther`). -/
theorem closureObject_keepAssign {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {block : Concrete.Block}
    {count : UInt32} {code : Concrete.Value} {arity : Nat} {values : List Concrete.Value}
    {x : Clight.Ident} {t : Clight.CType} {v : (clightModel program runtime).Value}
    (distinct : ∀ {y : Clight.Ident} {b : Concrete.Block} {s : Clight.CType},
      locals y = some (b, s) → b ≠ block) :
    ∀ memory b assigned, ClosureObject memory block count code arity values →
      locals x = some (b, t) →
      (clightModel program runtime).assign t memory b
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield v
        assigned → ClosureObject assigned block count code arity values :=
  fun _ _ _ object lookup assignment =>
    object.assignOther (composites := program.composites) (fun same => distinct lookup same.symm)
      assignment

/-- **One code pointer of a frame.** The premise `codesGlobal` of `reads_withCodePointers` for the
one code pointer `(identifier, block)`: `identifier` is no parameter or local variable of
`function` and names `block`. -/
theorem codesGlobal_singleton {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {identifier : Clight.Ident} {block : Concrete.Block}
    (absent : identifier ∉ (function.parameters ++ function.variables).map Prod.fst)
    (symbol : (clightModel program runtime).findSymbol identifier = some block) :
    ∀ code ∈ [(identifier, block)],
      code.1 ∉ (function.parameters ++ function.variables).map Prod.fst ∧
        (clightModel program runtime).findSymbol code.1 = some code.2 := by
  intro code member
  rw [List.mem_singleton] at member
  subst member
  exact ⟨absent, symbol⟩

end CertiLean.Runtime.Header.Inline
