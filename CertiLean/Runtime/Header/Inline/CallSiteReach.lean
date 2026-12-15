/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.CallSite

/-!
# Bodies that run to a statement

`CallsReturn` (`Runtime.Header.Inline.CallSite`) runs a statement to its return of a value that
is the same from every memory. A body whose last call returns a value that depends on the memory
of the call, such as a fresh pointer, needs the run up to that call separately from the call.

* `CallsReach program runtime function stop var statement pending temps`: the statement, followed
  by the statements `pending`, runs with the reader `var` and the temporaries `temps` to a
  statement with its pending statements, reader and temporaries in `stop`: the constructors
  `setTemp`, `call`, `external`, `next`, `sequence`, `assign` and `ifThenElse` of `CallsReturn`,
  at the same premises, and `here`, a state of `stop`. Labels, switches, gotos and by-value
  assignments of non-scalar types are not constructors.
* `CallsReach.callsReturn`: a body that reaches `stop`, from each state of which the body
  `CallsReturn` `w`, `CallsReturn` `w`.
* `CallsReach.steps`: its soundness for the small-step semantics, in a frame entered by the
  Clight1 entry into `locals`: from a frame memory for the reader (`FrameMemory`), for every
  continuation, a finite run reaches one state of `stop` at one frame memory for its reader.
-/

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The statement `statement`, followed by the statements `pending`, runs with the reader `var` of
the variables and the temporaries `temps` to a state of `stop` (a reader, a statement, its pending
statements and temporaries) in a frame of `function` of `clightModel program runtime`: `here` is a
state of `stop`, and `setTemp`, `call`, `external`, `next`, `sequence`, `assign` and `ifThenElse`
are the constructors of `CallsReturn` at the same premises, each holding for every memory. -/
inductive CallsReach (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function)
    (stop : (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        Prop) :
    (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        Prop where
  | here {var statement pending temps} (h : stop var statement pending temps) :
      CallsReach program runtime function stop var statement pending temps
  | setTemp {var x value pending temps u}
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hrest : CallsReach program runtime function stop var .skip pending (temps.set x u)) :
      CallsReach program runtime function stop var (.setTemp x value) pending temps
  | call {var result identifier callee args pending temps vs v}
      (target : CallTarget program function identifier callee)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (hcallee : Computes program runtime callee vs v)
      (hrest : CallsReach program runtime function stop var .skip pending (temps.set result v)) :
      CallsReach program runtime function stop var
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending temps
  | external {var result identifier externalFunction argumentTypes resultType convention args
      pending temps vs v}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args
        argumentTypes = some vs)
      (hcall : ∀ memory : Memory.State, ∃ trace callMemory,
        memory.PreservesExistingBlocks callMemory ∧
          (clightModel program runtime).externalCall externalFunction vs memory trace v
            callMemory)
      (hrest : CallsReach program runtime function stop var .skip pending
        (setOptionalTemp result v temps)) :
      CallsReach program runtime function stop var
        (.call result (.variable identifier (.function argumentTypes resultType convention))
          args)
        pending temps
  | next {var statement pending temps}
      (hrest : CallsReach program runtime function stop var statement pending temps) :
      CallsReach program runtime function stop var .skip (statement :: pending) temps
  | sequence {var first second pending temps}
      (hrest : CallsReach program runtime function stop var first (second :: pending) temps) :
      CallsReach program runtime function stop var (.sequence first second) pending temps
  | assign {var x t value pending temps u v}
      (hlocal : (x, t) ∈ function.parameters ++ function.variables)
      (byValue : scalarTypeBEq t t = true)
      (hvalue : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value = some u)
      (hcast : ∀ memory, (clightModel program runtime).cast u value.typeOf t memory = some v)
      (hrest : CallsReach program runtime function stop (setVariable var x t v) .skip pending
        temps) :
      CallsReach program runtime function stop var (.assign (.variable x t) value) pending temps
  | ifThenElse {var condition thenBranch elseBranch pending temps u decision}
      (hcondition : ∀ memory,
        evalExpr? (clightModel program runtime) var temps memory condition = some u)
      (hbool : ∀ memory,
        (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
      (hbranch : CallsReach program runtime function stop var
        (if decision then thenBranch else elseBranch) pending temps) :
      CallsReach program runtime function stop var (.ifThenElse condition thenBranch elseBranch)
        pending temps

/-- **A body that reaches statements that return.** When the statement reaches `stop` and the
body `CallsReturn` `w` from every state of `stop`, the statement `CallsReturn` `w`. -/
theorem CallsReach.callsReturn {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function}
    {stop : (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    {w : (clightModel program runtime).Value}
    (h : CallsReach program runtime function stop var statement pending temps)
    (returns : ∀ var statement pending temps, stop var statement pending temps →
      CallsReturn program runtime function var statement pending temps w) :
    CallsReturn program runtime function var statement pending temps w := by
  induction h with
  | here h => exact returns _ _ _ _ h
  | setTemp hvalue _ ih => exact .setTemp hvalue ih
  | call target hargs hcallee _ ih => exact .call target hargs hcallee ih
  | external target hargs hcall _ ih => exact .external target hargs hcall ih
  | next _ ih => exact .next ih
  | sequence _ ih => exact .sequence ih
  | assign hlocal byValue hvalue hcast _ ih => exact .assign hlocal byValue hvalue hcast ih
  | ifThenElse hcondition hbool _ ih => exact .ifThenElse hcondition hbool ih

/-- **Soundness of `CallsReach`.** In a frame of `function` entered by the Clight1 entry from
`initialMemory` into `locals`, a statement that reaches `stop`, followed by the statements
`pending`, executed in a frame memory for `var` (`FrameMemory`), runs to one state of `stop` at
one frame memory `reached` for its reader, before the same continuation, for every
continuation. -/
theorem CallsReach.steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {stop : (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
      Clight.Statement → List Clight.Statement → TempEnvironment (clightModel program runtime) →
        Prop}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)}
    (h : CallsReach program runtime function stop var statement pending temps) :
    ∀ {memory : Memory.State}, FrameMemory program runtime locals initialMemory memory var →
      ∃ var' statement' pending' temps' reached, stop var' statement' pending' temps' ∧
        FrameMemory program runtime locals initialMemory reached var' ∧
        ∀ continuation : Continuation (clightModel program runtime),
          ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.executing function statement (pendingContinuation pending continuation) locals
              temps memory) traces
            (.executing function statement' (pendingContinuation pending' continuation) locals
              temps' reached) := by
  induction h with
  | here h =>
    intro memory frame
    exact ⟨_, _, _, _, memory, h, frame, fun _ => ⟨_, .refl _⟩⟩
  | setTemp hvalue _ ih =>
    intro memory frame
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ := ih frame
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, .cons (.setTemp (evalExpr?_sound (frame.evalVar _) (hvalue memory))) steps⟩
  | @call var result identifier callee args pending temps vs v target hargs hcallee _ ih =>
    intro memory frame
    have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
    have resolution := laws.functionDefinitionResolution target.namesNodup identifier
      (.internal callee) target.member
    have hlocal : locals identifier = none :=
      ClightSemantics.FunctionEntry1.localAbsent entry target.absent
    obtain ⟨callMemory, preservation, callRun⟩ := hcallee.callReturn memory
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ :=
      ih (frame.preserved preservation)
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ :=
      callRun function result locals temps (pendingContinuation pending continuation)
    obtain ⟨restTraces, restSteps⟩ := run continuation
    exact ⟨_, .cons (.call rfl
      (.lvalue (.global hlocal resolution.symbol)
        (laws.fundefDereference (.internal callee) resolution.block))
      (evalArgs?_sound (frame.evalVar temps) (hargs memory))
      ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl) <|
      steps.trans restSteps⟩
  | @external var result identifier externalFunction argumentTypes resultType convention args
      pending temps vs v target hargs hcall _ ih =>
    intro memory frame
    have laws := (globalEnvironmentAtEveryMemory program runtime).atMemory memory
    have resolution := laws.functionDefinitionResolution target.namesNodup identifier
      (.external externalFunction argumentTypes resultType convention) target.member
    have hlocal : locals identifier = none :=
      ClightSemantics.FunctionEntry1.localAbsent entry target.absent
    obtain ⟨trace, callMemory, preservation, hexternal⟩ := hcall memory
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ :=
      ih (frame.preserved preservation)
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨restTraces, restSteps⟩ := run continuation
    exact ⟨_, .cons (.call rfl
      (.lvalue (.global hlocal resolution.symbol)
        (laws.fundefDereference (.external externalFunction argumentTypes resultType convention)
          resolution.block))
      (evalArgs?_sound (frame.evalVar temps) (hargs memory))
      ((laws.findFunctionAtZero _).trans resolution.functionPointer) rfl) <|
      .cons (.externalFunction hexternal) (.cons .returnState restSteps)⟩
  | next _ ih =>
    intro memory frame
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ := ih frame
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, .cons .skipSequence steps⟩
  | sequence _ ih =>
    intro memory frame
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ := ih frame
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, .cons .sequence steps⟩
  | @assign var x t value pending temps u v hlocal byValue hvalue hcast _ ih =>
    intro memory frame
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry hlocal
    have byValueT := byValueType_of_scalarTypeBEq byValue
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := v) byValueT lookup
    have casted := (byValueAssignment program runtime).castedAfterCast (hcast memory)
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ :=
      ih (frame.assign entry lookup byValueT casted assignment)
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, .cons (.assign (.local lookup) (evalExpr?_sound (frame.evalVar temps)
      (hvalue memory)) (hcast memory) assignment) steps⟩
  | ifThenElse hcondition hbool _ ih =>
    intro memory frame
    obtain ⟨var', statement', pending', temps', reached, stopped, frame', run⟩ := ih frame
    refine ⟨var', statement', pending', temps', reached, stopped, frame', fun continuation => ?_⟩
    obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, .cons (.ifThenElse (evalExpr?_sound (frame.evalVar _) (hcondition memory))
      (hbool memory)) steps⟩

end CertiLean.Runtime.Header.Inline
