/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Rebase
public import CertiLean.Simulation.Header.Inline.CallSiteOwned

/-!
# Runs of the bodies of `lean.h` to a postcondition

`CallsReturnFrom` and `CallsReturnOwned` fix the returned value before the body runs and evaluate
expressions that read no memory but the variables. A body that returns a new object, or reads or
writes a structure field, does not fit them. `Runs` (`Header.Inline.Loop`) has loops and no calls.
This module states the judgment for the bodies with calls, new objects and structure fields:

* `value? program runtime var temps memory e`: the value of an expression, with the reads through
  pointers and of structure fields in the concrete memory (`value?_sound`, for every expression).
* `CallReturns program runtime callee arguments memory final v`: a call returns `v` to every caller,
  whether it stores the result or not.
* `BodyRuns program runtime function locals owned Q falls statement pending memory var temps`: from
  this state of a frame, the statement and then the statements `pending` return a value `v` from a
  memory `m` with `Q m v`. Calls may change the blocks in `owned`, and a store goes into one of
  them. The body may end without a `return` statement when `falls` is true.
* `BodyRuns.steps`: its soundness for the small-step semantics.
* `Returned program runtime function arguments memory R`: a call returns a value with `R` to every
  caller and preserves the blocks of the caller.
* `Leaves entry body exit final`: what the end of a call does to the memory: it frees the blocks of
  the frame, the ones allocated between `entry` and `body`, and changes no other block.
* `returns_of_bodyRuns`: a body that runs from the memory after every entry returns a value with
  the postcondition, in a memory that preserves the blocks of the caller outside those passed to the
  call. The postcondition is about the memory after the frame is freed.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The values of the variables of a frame, by name and type. -/
abbrev Reader : Type := Clight.Ident → Clight.CType → Option Concrete.Value

section Values

/-- The place of the field `field` of the structure that a value of the type `type` points to. -/
def fieldPlace? (composites : CompositeEnvironment) (value : Option Concrete.Value)
    (type : Clight.CType) (field : Clight.Ident) : Option (Block × Offset × Bitfield) :=
  match value, type with
  | some (.pointer block offset), .struct name _ =>
    match FieldLayout.structFieldOffset composites name field with
    | some (delta, bits) => some (block, Offset.add offset delta, bits)
    | none => none
  | _, _ => none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
  (var : Reader) (temps : TempEnvironment (clightModel program runtime)) (memory : Memory.State)

/-- The value of an expression: the operations are those of the model, a variable reads `var`, a
temporary `temps`, and a dereference or a structure field reads `memory`. -/
def value? : Clight.Expr → Option Concrete.Value
  | .constInt bits _ => some (.int bits)
  | .constFloat bits _ => some (.float bits)
  | .constSingle bits _ => some (.single bits)
  | .constLong bits _ => some (.long bits)
  | .variable x type => var x type
  | .tempVariable x _ => temps x
  | .unary operation e _ =>
    match value? e with
    | some v => (clightModel program runtime).unary operation v e.typeOf memory
    | none => none
  | .binary operation left right _ =>
    match value? left, value? right with
    | some a, some b =>
      (clightModel program runtime).binary operation a left.typeOf b right.typeOf memory
    | _, _ => none
  | .cast e type =>
    match value? e with
    | some v => (clightModel program runtime).cast v e.typeOf type memory
    | none => none
  | .sizeOf measured _ =>
    some ((clightModel program runtime).sizeValue ((clightModel program runtime).sizeOf measured))
  | .alignOf measured _ =>
    some ((clightModel program runtime).alignValue ((clightModel program runtime).alignOf measured))
  | .dereference e type =>
    match value? e with
    | some (.pointer block offset) => Memory.dereferenceLocation type memory block offset .full
    | _ => none
  | .field e field type =>
    match fieldPlace? program.composites (value? e) e.typeOf field with
    | some (block, offset, bits) => Memory.dereferenceLocation type memory block offset bits
    | none => none
  | .addressOf .. => none

/-- The place of an expression that a statement assigns or whose address it takes: a dereference or
a structure field. -/
def place? : Clight.Expr → Option (Block × Offset × Bitfield)
  | .dereference e _ =>
    match value? program runtime var temps memory e with
    | some (.pointer block offset) => some (block, offset, .full)
    | _ => none
  | .field e field _ =>
    fieldPlace? program.composites (value? program runtime var temps memory e) e.typeOf field
  | _ => none

/-- The values of the arguments of a call, cast to the parameter types. -/
def values? : List Clight.Expr → List Clight.CType → Option (List Concrete.Value)
  | [], [] => some []
  | e :: es, type :: types =>
    match value? program runtime var temps memory e with
    | some v =>
      match (clightModel program runtime).cast v e.typeOf type memory, values? es types with
      | some u, some us => some (u :: us)
      | _, _ => none
    | none => none
  | _, _ => none

variable {program runtime var temps memory}
  {locals : LocalEnvironment (clightModel program runtime)}

/-- A temporary that was just set has its value. -/
theorem value?_set (x : Clight.Ident) (type : Clight.CType) (v : Concrete.Value) :
    value? program runtime var (temps.set x v) memory (.tempVariable x type) = some v :=
  ite_eq_left rfl

/-- The value of a cast. -/
theorem value?_cast {e : Clight.Expr} {v : Concrete.Value} (type : Clight.CType)
    (value : value? program runtime var temps memory e = some v) :
    value? program runtime var temps memory (.cast e type) =
      (clightModel program runtime).cast v e.typeOf type memory := by
  simp only [value?, value]
  rfl

/-- The parts of a place of a structure field. -/
theorem fieldPlace?_eq_some {composites : CompositeEnvironment} {value : Option Concrete.Value}
    {type : Clight.CType} {field : Clight.Ident} {place : Block × Offset × Bitfield}
    (h : fieldPlace? composites value type field = some place) :
    ∃ block offset name attributes delta bits, value = some (.pointer block offset) ∧
      type = .struct name attributes ∧
      FieldLayout.structFieldOffset composites name field = some (delta, bits) ∧
      place = (block, Offset.add offset delta, bits) := by
  unfold fieldPlace? at h
  split at h
  · next block offset name attributes =>
    split at h
    · next delta bits found =>
      cases h
      exact ⟨block, offset, name, attributes, delta, bits, rfl, rfl, found, rfl⟩
    · cases h
  · cases h

/-- **The values are those of the semantics**, when `var` reads the variables as they are. -/
theorem value?_sound
    (reads : ∀ x type v, var x type = some v →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x type) v) :
    ∀ (e : Clight.Expr) {v : Concrete.Value}, value? program runtime var temps memory e = some v →
      EvalExpr (clightModel program runtime) locals temps memory e v
  | .constInt .., _, h => by cases h; exact .constInt
  | .constFloat .., _, h => by cases h; exact .constFloat
  | .constSingle .., _, h => by cases h; exact .constSingle
  | .constLong .., _, h => by cases h; exact .constLong
  | .variable x type, v, h => reads x type v h
  | .tempVariable .., _, h => .temp h
  | .unary _ e _, _, h => by
    simp only [value?] at h
    split at h
    · next u hu => exact .unary (value?_sound reads e hu) h
    · cases h
  | .binary _ left right _, _, h => by
    simp only [value?] at h
    cases first : value? program runtime var temps memory left with
    | none => rw [first] at h; cases h
    | some a =>
      cases second : value? program runtime var temps memory right with
      | none => rw [first, second] at h; cases h
      | some b =>
        rw [first, second] at h
        exact .binary (value?_sound reads left first) (value?_sound reads right second) h
  | .cast e _, _, h => by
    simp only [value?] at h
    split at h
    · next u hu => exact .cast (value?_sound reads e hu) h
    · cases h
  | .sizeOf .., _, h => by cases h; exact .sizeOf
  | .alignOf .., _, h => by cases h; exact .alignOf
  | .dereference e _, _, h => by
    simp only [value?] at h
    split at h
    · next block offset hp => exact .lvalue (.dereference (value?_sound reads e hp)) h
    · cases h
  | .field e _ _, _, h => by
    simp only [value?] at h
    split at h
    · next block offset bits place =>
      obtain ⟨block', offset', name, attributes, delta, bits', hvalue, htype, hfield, same⟩ :=
        fieldPlace?_eq_some place
      cases same
      exact .lvalue (.structField (value?_sound reads e hvalue) htype hfield) h
    · cases h
  | .addressOf .., _, h => by cases h

/-- The places are those of the semantics. -/
theorem place?_sound
    (reads : ∀ x type v, var x type = some v →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x type) v)
    {e : Clight.Expr} {block : Block} {offset : Offset} {bits : Bitfield}
    (h : place? program runtime var temps memory e = some (block, offset, bits)) :
    EvalLValue (clightModel program runtime) locals temps memory e block offset bits := by
  cases e with
  | dereference e type =>
    simp only [place?] at h
    split at h
    · next b o hp => cases h; exact .dereference (value?_sound reads e hp)
    · cases h
  | field e field type =>
    simp only [place?] at h
    obtain ⟨block', offset', name, attributes, delta, bits', hvalue, htype, hfield, same⟩ :=
      fieldPlace?_eq_some h
    cases same
    exact .structField (value?_sound reads e hvalue) htype hfield
  | _ => simp [place?] at h

/-- The arguments are those of the semantics. -/
theorem values?_sound
    (reads : ∀ x type v, var x type = some v →
      EvalExpr (clightModel program runtime) locals temps memory (.variable x type) v) :
    ∀ (es : List Clight.Expr) (types : List Clight.CType) {vs : List Concrete.Value},
      values? program runtime var temps memory es types = some vs →
        EvalExprList (clightModel program runtime) locals temps memory es types vs
  | [], [], _, h => by cases h; exact .nil
  | e :: es, type :: types, _, h => by
    simp only [values?] at h
    split at h
    · next v hv =>
      split at h
      · next u us hu hus =>
        cases h
        exact .cons (value?_sound reads e hv) hu (values?_sound reads es types hus)
      · cases h
    · cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

end Values

/-- The call of the internal function `callee` on `arguments` from `memory` returns `v` to every
caller, in the memory `final`. The caller stores the result in a temporary or drops it. -/
def CallReturns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (callee : Clight.Function) (arguments : List Concrete.Value) (memory final : Memory.State)
    (v : Concrete.Value) : Prop :=
  ∀ (caller : Clight.Function) (result : Option Clight.Ident)
    (locals : LocalEnvironment (clightModel program runtime))
    (temps : TempEnvironment (clightModel program runtime))
    (continuation : Continuation (clightModel program runtime)),
    ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal callee) arguments (.call result caller locals temps continuation)
        memory) traces
      (.executing caller .skip continuation locals (setOptionalTemp result v temps) final)

/-- The call of the internal function `callee` on `arguments` from `memory` returns `v` to every
caller that stores the result in a temporary, in the memory `final`. -/
def CallReturnsBack (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (callee : Clight.Function) (arguments : List Concrete.Value) (memory final : Memory.State)
    (v : Concrete.Value) : Prop :=
  ∀ (caller : Clight.Function) (result : Clight.Ident)
    (locals : LocalEnvironment (clightModel program runtime))
    (temps : TempEnvironment (clightModel program runtime))
    (continuation : Continuation (clightModel program runtime)),
    ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal callee) arguments (.call (some result) caller locals temps continuation)
        memory) traces
      (.executing caller .skip continuation locals (temps.set result v) final)

/-- A call that returns to every caller returns to those that store the result. -/
theorem CallReturns.back {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {callee : Clight.Function} {arguments : List Concrete.Value} {memory final : Memory.State}
    {v : Concrete.Value} (returns : CallReturns program runtime callee arguments memory final v) :
    CallReturnsBack program runtime callee arguments memory final v :=
  fun caller result => returns caller (some result)

/-- A call that returns to the call continuation of every continuation returns to every caller. -/
theorem CallReturnsFrom.callReturns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {callee : Clight.Function}
    {arguments : List Concrete.Value} {memory final : Memory.State} {v : Concrete.Value}
    (returns : CallReturnsFrom program runtime callee arguments memory final v) :
    CallReturns program runtime callee arguments memory final v :=
  fun caller result locals temps continuation =>
    have ⟨_, steps⟩ := returns (.call result caller locals temps continuation)
    ⟨_, steps.trans (.single .returnState)⟩

/-- A call that returns to the call continuation of every continuation returns to every caller that
stores the result. -/
theorem CallReturnsFrom.back {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {callee : Clight.Function} {arguments : List Concrete.Value} {memory final : Memory.State}
    {v : Concrete.Value}
    (returns : CallReturnsFrom program runtime callee arguments memory final v) :
    CallReturnsBack program runtime callee arguments memory final v :=
  returns.callReturns.back

/-- The call of `function` on `arguments` from `memory` returns a value with `R` in a memory that
preserves the blocks of `memory`. -/
def Returned (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (arguments : List Concrete.Value) (memory : Memory.State)
    (R : Memory.State → Concrete.Value → Prop) : Prop :=
  ∃ v final, memory.PreservesExistingBlocks final ∧ R final v ∧
    CallReturnsBack program runtime function arguments memory final v

/-- A function that `Computes` a value returns it. -/
theorem Computes.returned {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List Concrete.Value} {v : Concrete.Value}
    (computes : Computes program runtime function arguments v) (memory : Memory.State)
    {R : Memory.State → Concrete.Value → Prop} (holds : ∀ final, R final v) :
    Returned program runtime function arguments memory R := by
  obtain ⟨final, preserved, run⟩ := computes.callReturnsFrom memory
  exact ⟨v, final, preserved, holds final, run.back⟩

/-- From the state `memory`, `var`, `temps` of a frame of `function` with the local variables
`locals`, some run of the statement and then of the statements `pending` returns a value `v` from
a memory `m` with `Q m v`:
* `return`, `returnNone`: the statement returns a value, cast to the return type, or nothing;
* `fallOff`: the body ends without a `return` statement, which is allowed when `falls` is true;
* `setTemp`, `assign`, `store`: it sets a temporary, a variable of the frame, or a place in a block
  of `owned`;
* `call`, `callBack`, `external`: it calls an internal function (`CallTarget`) or an external one
  (`ExternalTarget`), whose run from this memory changes the blocks of `owned` at most; `callBack`
  is for a callee whose run is known only for the callers that store the result;
* `next`, `sequence`, `label`, `ifThenElse`, `switch`, `goto`: the control statements. A body does
  not end at the end of a `switch`, so `falls` is false in its cases. -/
inductive BodyRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (locals : LocalEnvironment (clightModel program runtime))
    (owned : Concrete.Block → Prop) (Q : Memory.State → Concrete.Value → Prop) :
    Bool → Clight.Statement → List Clight.Statement → Memory.State → Reader →
      TempEnvironment (clightModel program runtime) → Prop where
  | return {falls e pending memory var temps u v}
      (value : value? program runtime var temps memory e = some u)
      (cast : (clightModel program runtime).cast u e.typeOf function.returnType memory = some v)
      (post : Q memory v) :
      BodyRuns program runtime function locals owned Q falls (.return (some e)) pending memory var
        temps
  | returnNone {falls pending memory var temps} (post : Q memory .undefined) :
      BodyRuns program runtime function locals owned Q falls (.return none) pending memory var temps
  | fallOff {memory var temps} (post : Q memory .undefined) :
      BodyRuns program runtime function locals owned Q true .skip [] memory var temps
  | setTemp {falls x e pending memory var temps u}
      (value : value? program runtime var temps memory e = some u)
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending memory var
        (temps.set x u)) :
      BodyRuns program runtime function locals owned Q falls (.setTemp x e) pending memory var temps
  | assign {falls x type e pending memory var temps u v}
      (declared : (x, type) ∈ function.parameters ++ function.variables)
      (byValue : ClightSemantics.ByValueType type)
      (value : value? program runtime var temps memory e = some u)
      (cast : (clightModel program runtime).cast u e.typeOf type memory = some v)
      (rest : ∀ block assigned, locals x = some (block, type) →
        (clightModel program runtime).assign type memory block Offset.zero .full v assigned →
        BodyRuns program runtime function locals owned Q falls .skip pending assigned
          (setDeclaredVariable var x type v) temps) :
      BodyRuns program runtime function locals owned Q falls (.assign (.variable x type) e) pending
        memory var temps
  | store {falls target e pending memory var temps block offset bits u v after}
      (place : place? program runtime var temps memory target = some (block, offset, bits))
      (inside : owned block)
      (value : value? program runtime var temps memory e = some u)
      (cast : (clightModel program runtime).cast u e.typeOf target.typeOf memory = some v)
      (stored : (clightModel program runtime).assign target.typeOf memory block offset bits v
        after)
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending after var
        temps) :
      BodyRuns program runtime function locals owned Q falls (.assign target e) pending memory var
        temps
  | call {falls result identifier callee args pending memory var temps vs v after}
      (target : CallTarget program function identifier callee)
      (arguments : values? program runtime var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (kept : memory.PreservesBlocksOutside owned after)
      (returns : CallReturns program runtime callee vs memory after v)
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending after var
        (setOptionalTemp result v temps)) :
      BodyRuns program runtime function locals owned Q falls
        (.call result (.variable identifier (ClightSemantics.functionType callee)) args)
        pending memory var temps
  | callBack {falls result identifier callee args pending memory var temps vs v after}
      (target : CallTarget program function identifier callee)
      (arguments : values? program runtime var temps memory args
        (callee.parameters.map Prod.snd) = some vs)
      (kept : memory.PreservesBlocksOutside owned after)
      (returns : CallReturnsBack program runtime callee vs memory after v)
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending after var
        (temps.set result v)) :
      BodyRuns program runtime function locals owned Q falls
        (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
        pending memory var temps
  | external {falls result identifier externalFunction argumentTypes resultType convention args
      pending memory var temps vs trace v after}
      (target : ExternalTarget program function identifier externalFunction argumentTypes
        resultType convention)
      (arguments : values? program runtime var temps memory args argumentTypes = some vs)
      (kept : memory.PreservesBlocksOutside owned after)
      (returns : runtime.externalCall externalFunction vs memory trace v after)
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending after var
        (setOptionalTemp result v temps)) :
      BodyRuns program runtime function locals owned Q falls
        (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
        pending memory var temps
  | next {falls statement pending memory var temps}
      (rest : BodyRuns program runtime function locals owned Q falls statement pending memory var
        temps) :
      BodyRuns program runtime function locals owned Q falls .skip (statement :: pending) memory var
        temps
  | sequence {falls first second pending memory var temps}
      (rest : BodyRuns program runtime function locals owned Q falls first (second :: pending)
        memory var temps) :
      BodyRuns program runtime function locals owned Q falls (.sequence first second) pending memory
        var temps
  | label {falls name body pending memory var temps}
      (rest : BodyRuns program runtime function locals owned Q falls body pending memory var
        temps) :
      BodyRuns program runtime function locals owned Q falls (.label name body) pending memory var
        temps
  | ifThenElse {falls condition thenBranch elseBranch pending memory var temps u decision}
      (value : value? program runtime var temps memory condition = some u)
      (truth : (clightModel program runtime).boolValue u condition.typeOf memory = some decision)
      (rest : BodyRuns program runtime function locals owned Q falls
        (if decision then thenBranch else elseBranch) pending memory var temps) :
      BodyRuns program runtime function locals owned Q falls
        (.ifThenElse condition thenBranch elseBranch) pending memory var temps
  | switch {falls discriminant cases pending memory var temps u argument}
      (value : value? program runtime var temps memory discriminant = some u)
      (selected : (clightModel program runtime).switchArgument u discriminant.typeOf =
        some argument)
      (rest : BodyRuns program runtime function locals owned Q false
        (sequenceOfLabeledStatements (selectSwitch argument cases)) [] memory var temps) :
      BodyRuns program runtime function locals owned Q falls (.switch discriminant cases) pending
        memory var temps
  | goto {falls label pending statement pending' memory var temps}
      (found : ∀ continuation : Continuation (clightModel program runtime),
        findLabel label function.body continuation =
          some (statement, pendingContinuation pending' continuation))
      (rest : BodyRuns program runtime function locals owned Q falls statement pending' memory var
        temps) :
      BodyRuns program runtime function locals owned Q falls (.goto label) pending memory var temps
  /-- Execute a statement proved directly in the small-step semantics, such as
  a loop writing into a fresh buffer. It must reach the same continuation
  and preserve every block outside the frame's writable set. -/
  | segment {falls statement pending memory var temps after later}
      (kept : memory.PreservesBlocksOutside owned after)
      (steps : ∀ k : Continuation (clightModel program runtime), ∃ traces,
        Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing function statement k locals temps memory) traces
          (.executing function .skip k locals later after))
      (rest : BodyRuns program runtime function locals owned Q falls .skip pending after var later) :
      BodyRuns program runtime function locals owned Q falls statement pending memory var temps

/-- A store into a block of `owned` keeps a frame memory: no variable of the frame is in it. -/
theorem OwnedFrameMemory.stored {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {initialMemory memory after : Memory.State} {var : Reader}
    (frame : OwnedFrameMemory program runtime locals owned initialMemory memory var)
    {type : Clight.CType} {block : Block} {offset : Offset} {bits : Bitfield} {v : Concrete.Value}
    (inside : owned block)
    (assignment : (clightModel program runtime).assign type memory block offset bits v after) :
    OwnedFrameMemory program runtime locals owned initialMemory after var where
  allocated :=
    Memory.LocalAllocationInvariant.assign (runtime := runtime) frame.allocated assignment
  localsOutside := frame.localsOutside
  preserves := frame.preserves.assignLocation (.inr inside) assignment
  reads h := by
    rcases frame.reads h with ⟨other, lookup, dereference⟩ | global
    · exact .inl ⟨other, lookup, (assignmentSeparation program runtime).preservesOtherDereference
        (fun same => frame.localsOutside lookup (same ▸ inside)) assignment dereference⟩
    · exact .inr global

/-- **Soundness of `BodyRuns`.** In a frame entered by the Clight1 entry, a statement that runs with
the postcondition `Q` returns a value `v` from a memory with `Q`, to the call continuation of every
continuation, in the memory after the blocks of the frame are freed. When the body may end without a
`return` statement (`falls`), the continuation must be the one of a call. -/
theorem BodyRuns.steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {initialMemory bodyMemory : Memory.State}
    {locals : LocalEnvironment (clightModel program runtime)}
    {entryTemps : TempEnvironment (clightModel program runtime)}
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime) function
      arguments initialMemory locals entryTemps bodyMemory)
    {owned : Concrete.Block → Prop} {Q : Memory.State → Concrete.Value → Prop} {falls : Bool}
    {statement : Clight.Statement} {pending : List Clight.Statement} {memory : Memory.State}
    {var : Reader} {temps : TempEnvironment (clightModel program runtime)}
    (runs : BodyRuns program runtime function locals owned Q falls statement pending memory var
      temps) :
    OwnedFrameMemory program runtime locals owned initialMemory memory var →
      ∃ v exit final, Q exit v ∧ initialMemory.PreservesBlocksOutside owned final ∧
        exit.freeList (blocksOfLocals program.composites locals) = some final ∧
        ∀ continuation : Continuation (clightModel program runtime),
          (falls = true → continuation.IsCall) →
            ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
              (.executing function statement (pendingContinuation pending continuation) locals temps
                memory) traces
              (.returning v continuation.callContinuation final) := by
  have ends : ∀ {memory : Memory.State} {var : Reader},
      OwnedFrameMemory program runtime locals owned initialMemory memory var →
        ∃ final, memory.freeList (blocksOfLocals program.composites locals) = some final ∧
          initialMemory.PreservesBlocksOutside owned final := by
    intro memory var frame
    obtain ⟨final, free⟩ :=
      frame.allocated.freeLocalsExists ((functionEntryLocalBlocksInjective program runtime) entry)
    exact ⟨final, free, frame.preserves.freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) free⟩
  induction runs with
  | @«return» _ e pending memory var temps u v value cast post =>
    intro frame
    obtain ⟨final, free, preserves⟩ := ends frame
    refine ⟨_, _, final, post, preserves, free, fun continuation _ => ?_⟩
    rw [← pendingContinuation_callContinuation pending]
    exact ⟨_, .single (.returnSome (value?_sound (frame.evalVar _) _ value) cast free)⟩
  | @returnNone _ pending memory var temps post =>
    intro frame
    obtain ⟨final, free, preserves⟩ := ends frame
    refine ⟨_, _, final, post, preserves, free, fun continuation _ => ?_⟩
    rw [← pendingContinuation_callContinuation pending]
    exact ⟨_, .single (.returnNone free)⟩
  | fallOff post =>
    intro frame
    obtain ⟨final, free, preserves⟩ := ends frame
    refine ⟨_, _, final, post, preserves, free, fun continuation call => ?_⟩
    rw [Continuation.callContinuation_of_isCall (call rfl)]
    exact ⟨_, .single (.skipCall (call rfl) free)⟩
  | setTemp value _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons (.setTemp (value?_sound (frame.evalVar _) _ value)) steps⟩
  | assign declared byValue value cast _ ih =>
    intro frame
    obtain ⟨block, lookup⟩ := ClightSemantics.FunctionEntry1.localLookup entry declared
    obtain ⟨assigned, assignment⟩ :=
      (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := runtime)
        frame.allocated).scalar (value := _) byValue lookup
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih block assigned lookup assignment
      (frame.assignBy Program.eq_of_declarationTypeBEq entry lookup byValue
        ((byValueAssignment program runtime).castedAfterCast cast) assignment)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons (.assign (.local lookup) (value?_sound (frame.evalVar _) _ value) cast
      assignment) steps⟩
  | store place inside value cast stored _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih (frame.stored inside stored)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons (.assign (place?_sound (frame.evalVar _) place)
      (value?_sound (frame.evalVar _) _ value) cast stored) steps⟩
  | @call _ result _ _ _ pending _ _ temps _ _ _ target arguments kept returns _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih (frame.preserved kept)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    obtain ⟨_, callee⟩ := returns function result locals temps
      (pendingContinuation pending continuation)
    exact ⟨_, .cons (target.callStep (FunctionEntry1.localAbsent entry target.absent)
      (values?_sound (frame.evalVar _) _ _ arguments)) (callee.trans steps)⟩
  | @callBack _ result _ _ _ pending _ _ temps _ _ _ target arguments kept returns _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih (frame.preserved kept)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    obtain ⟨_, callee⟩ := returns function result locals temps
      (pendingContinuation pending continuation)
    exact ⟨_, .cons (target.callStep (FunctionEntry1.localAbsent entry target.absent)
      (values?_sound (frame.evalVar _) _ _ arguments)) (callee.trans steps)⟩
  | external target arguments kept returns _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih (frame.preserved kept)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, (target.callSteps (FunctionEntry1.localAbsent entry target.absent)
      (values?_sound (frame.evalVar _) _ _ arguments) returns).trans steps⟩
  | next _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons .skipSequence steps⟩
  | sequence _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons .sequence steps⟩
  | label _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons .label steps⟩
  | ifThenElse value truth _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation call
    exact ⟨_, .cons (.ifThenElse (value?_sound (frame.evalVar _) _ value) truth) steps⟩
  | @switch _ _ _ pending _ _ _ _ _ value selected _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run (.switch (pendingContinuation pending continuation)) nofun
    have outer : (Continuation.switch (pendingContinuation pending continuation)).callContinuation =
        continuation.callContinuation :=
      pendingContinuation_callContinuation pending continuation
    rw [outer] at steps
    exact ⟨_, .cons (.switch (value?_sound (frame.evalVar _) _ value) selected) steps⟩
  | @goto _ label pending statement pending' _ _ _ found _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih frame
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, steps⟩ := run continuation.callContinuation fun falls => by
      rw [Continuation.callContinuation_of_isCall (call falls)]
      exact call falls
    rw [Continuation.callContinuation_callContinuation] at steps
    have reached : findLabel label function.body
        (pendingContinuation pending continuation).callContinuation =
          some (statement, pendingContinuation pending' continuation.callContinuation) := by
      rw [pendingContinuation_callContinuation]
      exact found _
    exact ⟨_, .cons (.goto reached) steps⟩
  | @segment _ _ pending _ _ _ _ _ kept segment _ ih =>
    intro frame
    obtain ⟨v, exit, final, post, preserves, free, run⟩ := ih (frame.preserved kept)
    refine ⟨v, exit, final, post, preserves, free, fun continuation call => ?_⟩
    obtain ⟨_, first⟩ := segment (pendingContinuation pending continuation)
    obtain ⟨_, rest⟩ := run continuation call
    exact ⟨_, first.trans rest⟩

/-- The end of a call entered at `entry`, whose body started at `body`: the memory `final` is the
memory `exit` without the blocks of the frame, which are valid in `body` and not in `entry`. -/
structure Leaves (entry body exit final : Memory.State) : Prop where
  /-- No block is allocated. -/
  frontier : final.nextBlock = exit.nextBlock
  /-- A block that is not of the frame keeps its contents and permissions. -/
  agrees : ∀ block, entry.validBlock block ∨ ¬ body.validBlock block → exit.AgreesAt final block

/-- **The call of a body that runs.** Let the names of the parameters and variables of `function` be
distinct, and the arguments be values of the by-value types of its parameters. When the body runs
(`BodyRuns`) from the memory after every entry, whose locals are blocks that the caller does not
have, with the postcondition that `G` holds after the frame is freed, then the call returns a value
with `G` to every caller, in a memory that preserves the blocks of the caller outside the set
`passed` of the blocks that the call may change. -/
theorem returns_of_bodyRuns {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List Concrete.Value} {memory : Memory.State}
    (passed : Concrete.Block → Prop) (passedValid : ∀ block, passed block → memory.validBlock block)
    {G : Memory.State → Concrete.Value → Prop}
    (names : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (body : ∀ {locals temps bodyMemory}, memory.PreservesExistingBlocks bodyMemory →
      (∀ {x block type}, locals x = some (block, type) →
        ¬ memory.validBlock block ∧ bodyMemory.validBlock block) →
      BodyRuns program runtime function locals
        (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
        (fun exit v => ∀ final, Leaves memory bodyMemory exit final → G final v)
        true function.body [] bodyMemory (declaredParameterValue? function.parameters arguments)
        temps) :
    ∃ v final, memory.PreservesBlocksOutside passed final ∧ G final v ∧
      CallReturns program runtime function arguments memory final v := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments memory names byValue length
  have allocated := Memory.functionEntry_localAllocationInvariant program runtime entry
  have entered := Memory.functionEntry_preservesExistingBlocks program runtime entry
  have frame := (FrameMemory.ofFunctionEntry entry byValue casted
    (var := declaredParameterValue? function.parameters arguments)
    member_of_declaredParameterValue?).toOwned
      (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
      fun {_ block _} lookup inside => by
        rcases inside with inside | fresh
        · exact functionEntryPreexistingBlockDistinctFromLocals program runtime entry
            (passedValid block inside) lookup rfl
        · have valid := allocated.blockValid lookup
          unfold Memory.State.validBlock at valid
          omega
  obtain ⟨v, exit, final, post, preserves, free, run⟩ := (body entered fun lookup =>
    ⟨fun valid => functionEntryPreexistingBlockDistinctFromLocals program runtime entry valid lookup
      rfl, allocated.blockValid lookup⟩).steps entry frame
  refine ⟨v, final, preserves.mono fun block valid inside => ?_, post final ⟨?_, ?_⟩,
    fun caller result locals temps continuation => ?_⟩
  · rcases inside with inside | fresh
    · exact inside
    · have frontier := entered.frontierMonotone
      unfold Memory.State.validBlock at valid
      omega
  · exact exit.nextBlock_freeList free
  · intro block outside
    refine exit.freeList_agreesAt_of_blocks_ne (fun range member same => ?_) free
    obtain ⟨_, _, lookup⟩ := Concrete.Runtime.localBlock_of_mem_blocksOfLocals member
    rcases outside with valid | invalid
    · exact Memory.functionEntry_blocksOfLocalsFresh program runtime entry range member
        (same ▸ valid)
    · exact invalid (same ▸ allocated.blockValid lookup)
  · obtain ⟨_, steps⟩ := run (.call result caller locals temps continuation) fun _ => trivial
    exact ⟨_, (Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps).trans
      (.single .returnState)⟩

/-- The call of a body that runs and passes no block: it preserves every block of the caller. -/
theorem returned_of_bodyRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List Concrete.Value}
    {memory : Memory.State} {G : Memory.State → Concrete.Value → Prop}
    (names : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (body : ∀ {locals temps bodyMemory}, memory.PreservesExistingBlocks bodyMemory →
      (∀ {x block type}, locals x = some (block, type) →
        ¬ memory.validBlock block ∧ bodyMemory.validBlock block) →
      BodyRuns program runtime function locals
        (fun block => bodyMemory.nextBlock.toNat ≤ block.toNat)
        (fun exit v => ∀ final, Leaves memory bodyMemory exit final → G final v)
        true function.body [] bodyMemory (declaredParameterValue? function.parameters arguments)
        temps) :
    Returned program runtime function arguments memory G := by
  obtain ⟨v, final, preserves, post, run⟩ := returns_of_bodyRuns (G := G) (fun _ => False)
    (fun _ inside => inside.elim) names byValue length casted
    (fun {_ _ _} entered fresh => by simpa only [false_or] using body entered fresh)
  exact ⟨v, final, preserves.preservesExistingBlocks fun _ _ inside => inside, post, run.back⟩

end CertiLean.Runtime.Header.Inline
