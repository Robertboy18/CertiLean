/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Let.PapSetters
import LeanCodegen.Simulation.Concrete.Closure.Resolution
import LeanCodegen.Simulation.Concrete.Closure.Initialization

/-!
# Setter statements of a partial application in the concrete Clight model

A setter statement `lean_closure_set(x, i, y_i);` of a partial-application let
`let x := pap f ys`, run in `Concrete.clightModel program runtime` for a runtime that includes the
closure layer:

* `PapSetterSetting`: the setting of the setter statements (the program input, the closure layer,
  the entry locals of the function and the absence of `lean_closure_set` from its variables);
* `ClosureHeaderRead`: the header reads of a closure block that `lean_closure_set` checks, from
  the allocator call by `ClosureHeaderRead.of_closureAllocationMemory`;
* `PapAllocationFresh`: the allocation statement allocates a fresh closure and its destination
  block is valid;
* `exists_papSetterExecution`: if the target evaluates to the pointer to a closure block whose
  header reads give the closure tag and `numFixed > i` fixed arguments, the argument evaluates to
  a value that the cast to `lean_object *` leaves unchanged, and the store of that value at
  `closureArgumentOffset i` succeeds, then the statement has a `PapSetterExecution` with the empty
  trace that ends in the stored memory, so `PapSetterExecution.steps` runs it to `skip`;
* `ClosureRuntimeLayer.Includes.setterCalls_of_assign`: after the allocator call and the
  assignment of its result into a block of the memory before the allocation, the external calls
  `lean_closure_set(x, i, targets[i])` for `i < targets.length ≤ numFixed` run as the stores
  `closureSetMemory` of the fresh block;
* `evalLocal_of_assign`: after the destination store of the allocation statement, the local `x`
  of type `lean_object *` evaluates to the stored pointer;
* `closureSetMemory_agreesAt_of_ne` and `evalLocal_of_assign_of_closureSetMemory`: the setter
  stores into the closure block keep every other block, so `x` still evaluates to the pointer
  after any run of them;
* `cast_objectPointer_self`: the cast from `lean_object *` to itself keeps a pointer and a 64-bit
  integer;
* `exists_papSetterRuns`: the whole list of setter statements on `lean_object *` variables or
  temporaries holding a pointer or a 64-bit integer has a `PapSetterRuns` without setup in the
  concrete model, for every function entry, so `PapSetterRuns.steps_append` with no statements
  after them runs their source sequence to `skip`, ending in the fixed-argument stores `closureSetMemory` of the list of values that the arguments hold, position by position;
* `exists_papSetterRuns_zipIdx`: the same for the entries `surfaceArguments.zipIdx.zip
  loweredArguments` of `lowerClosureSetEntries_zipIdx`, whose indices start at `0`;
* `exists_papSetterRuns_of_assign`: the same from the memory after the allocator call and the
  assignment of the fresh closure pointer into the target, with the header reads, writable slots,
  target read and argument reads derived from the memory before the allocation;
* `exists_papSetterRuns_of_papAllocationExecution`: the same from the final memory of a
  `PapAllocationExecution` whose allocator call is `closureAllocationMemory` and returns the fresh
  closure pointer, as `exists_papAllocationExecution` provides.

Not covered here: erased arguments `lean_box(0)` (whose call is a setup statement), and the
closure relation of the block after the setter calls from the assigned memory.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Closure

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.CompCert.V318.Concrete.Runtime

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}

/--
The setting of the setter statements `lean_closure_set(x, i, y_i);` of a partial-application let
in the generated function `function`, entered with the locals `locals`, in the concrete Clight
model of `program` for the runtime `runtime`, with the closure declarations `header` of the
header of `certified`:

* `input`: `program` is the program assembled by `certified`;
* `includes`: `runtime` includes the closure layer (`lean_alloc_closure`, `lean_closure_set`);
* `allocation`: `locals` is the local allocation of an entry of `function`;
* `setterAbsent`: no parameter or automatic variable of `function` has the identifier of
  `lean_closure_set`.
-/
structure PapSetterSetting
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (function : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime)) : Prop where
  input : program.input = certified.program
  includes : ClosureRuntimeLayer.Includes runtime
  allocation :
    ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime) function locals
  setterAbsent :
    header.setterIdentifier ∉ (function.parameters ++ function.variables).map Prod.fst

/--
The block `block` of `memory` reads as the header of a closure with `numFixed` fixed arguments,
as the external call `lean_closure_set` of the closure layer checks it:

* `numFixedFit`: `numFixed < 2 ^ 16` (`lean.h` stores it in a 16-bit field);
* `header`: the 32-bit word at offset 4 carries the closure tag in its bits 24 to 31;
* `fixedCountRead`: the unsigned 16-bit word at offset 18 reads `numFixed`.
-/
structure ClosureHeaderRead (memory : Memory.State) (block : Block) (numFixed : Nat) : Prop where
  numFixedFit : numFixed < 2 ^ 16
  header :
    ∃ carrier, memory.load .int32 block 4 = some (.int carrier) ∧
      Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag
  fixedCountRead : memory.load .int16Unsigned block 18 = some (halfwordValue numFixed)

/--
A closure header read of `block` in `memory` holds in every memory `memory'` whose 32-bit load at
offset 4 and unsigned 16-bit load at offset 18 of `block` are those of `memory`.
-/
theorem ClosureHeaderRead.of_load_eq
    {memory memory' : Memory.State} {block : Block} {numFixed : Nat}
    (closure : ClosureHeaderRead memory block numFixed)
    (header : memory'.load .int32 block 4 = memory.load .int32 block 4)
    (fixedCount : memory'.load .int16Unsigned block 18 = memory.load .int16Unsigned block 18) :
    ClosureHeaderRead memory' block numFixed := by
  obtain ⟨carrier, headerRead, tagRead⟩ := closure.header
  exact ⟨closure.numFixedFit, ⟨carrier, header.trans headerRead, tagRead⟩,
    fixedCount.trans closure.fixedCountRead⟩

/--
After the allocator call `closureAllocationMemory` from `memory` with `numFixed < 2 ^ 16` fixed
arguments, the fresh block `memory.nextBlock` reads as the header of a closure with `numFixed`
fixed arguments.
-/
theorem ClosureHeaderRead.of_closureAllocationMemory
    {memory allocatedMemory : Memory.State} {code : Value} {arity numFixed : Nat}
    (allocated : closureAllocationMemory memory code arity numFixed = some allocatedMemory)
    (numFixedFit : numFixed < 2 ^ 16) :
    ClosureHeaderRead allocatedMemory memory.nextBlock numFixed :=
  ⟨numFixedFit,
    ⟨closureHeaderWord, closureAllocationMemory_headerRead allocated,
      extractBitfield_closureHeaderWord⟩,
    closureAllocationMemory_fixedCountRead allocated⟩

/--
In the concrete Clight model of `program`, whose input is the assembled program of `certified`, for
a runtime that includes the closure layer, a lowered setter statement
`lean_closure_set(target, index, argument);` runs from the entry of `function` with the empty trace
to the memory `finalMemory` of the store of `argument` at `closureArgumentOffset index` in the
closure block `block`, provided `function` does not declare the setter, the target of type
`lean_object *` evaluates to `block`, the header of `block` reads as a closure with
`numFixed > index` fixed arguments, and the argument evaluates to `argument`, which the cast to
`lean_object *` leaves unchanged.
-/
theorem exists_papSetterExecution
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory finalMemory : Memory.State}
    (setting : PapSetterSetting certified program runtime header function locals)
    {targetClight argumentClight : Clight.Expr}
    {block : Block}
    {argument : Value}
    {index numFixed : Nat}
    (targetEvaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory targetClight
        (.pointer block Offset.zero))
    (targetType :
      targetClight.typeOf = RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (argumentEvaluation :
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory argumentClight
        argument)
    (argumentCast :
      (clightModel program runtime).cast argument argumentClight.typeOf
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory =
        some argument)
    (indexFit : index < numFixed)
    (closure : ClosureHeaderRead memory block numFixed)
    (store :
      memory.store .int64 block (closureArgumentOffset index) argument =
        some finalMemory) :
    ∃ execution :
        PapSetterExecution header targetClight index argumentClight locals temps memory
          finalMemory,
      execution.trace = runtime.emptyTrace := by
  have numFixedFit := closure.numFixedFit
  obtain ⟨carrier, headerRead, tagRead⟩ := closure.header
  have indexLiteral : index < 2 ^ 63 := by omega
  have targetCast :
      (clightModel program runtime).cast (.pointer block Offset.zero) targetClight.typeOf
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory =
        some (.pointer block Offset.zero) := by
    rw [targetType]
    rfl
  have indexCast :=
    emittedConstructorNaturalCast program runtime index memory
  rw [emittedConstructorNaturalValue_of_lt indexLiteral] at indexCast
  exact ⟨{
    target :=
      setterTarget_of_function_entry certified program setting.input runtime header
        setting.allocation setting.setterAbsent
    argumentValues := [.pointer block Offset.zero, constructorNaturalValue index, argument]
    arguments :=
      .cons targetEvaluation targetCast <|
      .cons
        (evalEmittedNatLiteral (clightModel program runtime) LP64ClightContext.context
          locals temps memory index)
        indexCast <|
      .cons argumentEvaluation argumentCast <|
      .nil
    trace := runtime.emptyTrace
    resultValue := .undefined
    externalCall :=
      setting.includes.setter indexFit numFixedFit headerRead tagRead closure.fixedCountRead
        store
  }, rfl⟩

/--
In the concrete Clight model of `program`, after the assignment of a pointer to a local of type
`lean_object *` (the destination store of the allocation statement), the local evaluates to that
pointer.
-/
theorem evalLocal_of_assign
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory assignedMemory : Memory.State}
    {identifier : Clight.Ident}
    {block pointerBlock : Block}
    {pointerOffset : Offset}
    (lookup :
      locals identifier =
        some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (assigned :
      Memory.assign program.composites
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
        Offset.zero .full (.pointer pointerBlock pointerOffset) assignedMemory) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps assignedMemory
      (.variable identifier (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      (.pointer pointerBlock pointerOffset) :=
  .lvalue (.local lookup)
    (Memory.assign_readback_of_canonical (chunk := .int64) rfl trivial assigned)

/--
A run `closureSetMemory block index values` of fixed-argument stores into `block` keeps every
other block `observed` unchanged.
-/
theorem closureSetMemory_agreesAt_of_ne
    {block observed : Block} :
    ∀ {index : Nat} {values : List Value} {memory finalMemory : Memory.State},
      observed ≠ block →
      closureSetMemory block index values memory = some finalMemory →
      memory.AgreesAt finalMemory observed := by
  intro index values
  induction values generalizing index with
  | nil =>
      intro memory finalMemory _ set
      simp only [closureSetMemory, Option.some.injEq] at set
      rw [← set]
      exact Memory.State.AgreesAt.refl memory observed
  | cons value values ih =>
      intro memory finalMemory different set
      obtain ⟨stored, store, rest⟩ := closureSetMemory_cons set
      exact (Memory.State.store_agreesAt_of_ne different store).trans (ih different rest)

/--
In the concrete Clight model of `program`, after the assignment of a pointer to a local of type
`lean_object *` and a run of fixed-argument stores `closureSetMemory` into another block, the
local evaluates to that pointer.
-/
theorem evalLocal_of_assign_of_closureSetMemory
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory assignedMemory setMemory : Memory.State}
    {identifier : Clight.Ident}
    {block closureBlock pointerBlock : Block}
    {pointerOffset : Offset}
    {index : Nat}
    {values : List Value}
    (lookup :
      locals identifier =
        some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (assigned :
      Memory.assign program.composites
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
        Offset.zero .full (.pointer pointerBlock pointerOffset) assignedMemory)
    (different : block ≠ closureBlock)
    (set : closureSetMemory closureBlock index values assignedMemory = some setMemory) :
    ClightSemantics.EvalExpr (clightModel program runtime) locals temps setMemory
      (.variable identifier (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
      (.pointer pointerBlock pointerOffset) := by
  refine .lvalue (.local lookup) ?_
  have readback :
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) assignedMemory
          block Offset.zero .full =
        some (.pointer pointerBlock pointerOffset) :=
    Memory.assign_readback_of_canonical (chunk := .int64) rfl trivial assigned
  show Memory.dereferenceLocation _ setMemory block Offset.zero .full = _
  rw [← (closureSetMemory_agreesAt_of_ne different set).dereferenceLocation]
  exact readback

/--
In the concrete Clight model, the cast from `lean_object *` to `lean_object *` leaves a pointer and
a 64-bit integer (a boxed scalar) unchanged.
-/
theorem cast_objectPointer_self
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {memory : Memory.State}
    {argument : Value}
    (shape :
      (∃ block offset, argument = .pointer block offset) ∨ ∃ bits, argument = .long bits) :
    (clightModel program runtime).cast argument
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory =
      some argument := by
  rcases shape with ⟨block, offset, rfl⟩ | ⟨bits, rfl⟩ <;> rfl

/--
In the concrete Clight model of `program`, for a runtime that includes the closure layer, the
lowered setter statements of `lowered` on the target variable `x` of type `lean_object *` have a
`PapSetterRuns` without setup, for every function entry, from `memory` to the memory
`finalMemory` of
`closureSetMemory closureBlock index values memory`, for a list `values` with one value per entry
of `lowered`, provided:
the indices of `lowered` are `index, index + 1, …` with `index + lowered.length ≤ numFixed`; the
block `closureBlock` reads as a closure with `numFixed` fixed arguments whose slots are writable;
`x` reads the pointer to `closureBlock`; and the argument of each entry holds the value at the same
position of `values`, a pointer or a 64-bit integer, either as a `lean_object *` variable of the
frame outside `closureBlock` that reads it in `memory` or as a `lean_object *` temporary bound to
it.
-/
theorem exists_papSetterRuns
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : PapSetterSetting certified program runtime header function locals)
    {targetIdentifier : Clight.Ident}
    {targetBlock closureBlock : Block}
    {numFixed : Nat}
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetDifferent : targetBlock ≠ closureBlock) :
    ∀ {lowered : List ((Surface.Expr × Nat) × Clight.Expr)} {values : List Value} {index : Nat}
      {memory : Memory.State},
      lowered.map (fun entry => entry.1.2) = List.range' index lowered.length →
      index + lowered.length ≤ numFixed →
      ClosureHeaderRead memory closureBlock numFixed →
      (∀ position, position < lowered.length →
        memory.validAccess .int64 closureBlock (closureArgumentOffset (index + position))
          .writable = true) →
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory
          targetBlock Offset.zero .full =
        some (.pointer closureBlock Offset.zero) →
      values.length = lowered.length →
      (∀ entry value, (entry, value) ∈ lowered.zip values →
        ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
            ∃ bits, value = .long bits) ∧
          ((∃ identifier block,
              entry.2 =
                  .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                locals identifier =
                  some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                block ≠ closureBlock ∧
                Memory.dereferenceLocation
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                    Offset.zero .full =
                  some value) ∨
            ∃ identifier,
              entry.2 =
                  .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                temps identifier = some value)) →
      ∃ finalMemory,
        closureSetMemory closureBlock index values memory = some finalMemory ∧
          ∀ functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime),
            Nonempty
              (PapSetterRuns header
                (.variable targetIdentifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
                (fun _ => []) functionEntry locals lowered temps memory temps finalMemory) := by
  intro lowered
  induction lowered with
  | nil =>
      intro values index memory _ _ _ _ _ valuesLength _
      cases values with
      | nil =>
          exact ⟨memory, rfl, fun _ => ⟨PapSetterRuns.nil temps memory⟩⟩
      | cons _ _ => simp at valuesLength
  | cons entry entries ih =>
      intro values index memory indices fits closure writable targetRead valuesLength arguments
      cases values with
      | nil => simp at valuesLength
      | cons value values =>
      obtain ⟨⟨surface, entryIndex⟩, argumentClight⟩ := entry
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at indices
      obtain ⟨indexEq, restIndices⟩ := indices
      obtain ⟨shape, argument⟩ :=
        arguments _ _ (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      subst indexEq
      obtain ⟨stored, store⟩ :=
        memory.store_exists_of_validAccess .int64 closureBlock
          (closureArgumentOffset entryIndex) value (by simpa using writable 0 (by simp))
      have argumentEvaluation :
          ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
            argumentClight value ∧
            argumentClight.typeOf =
              RuntimeHeaderClight.objectPointerType LP64ClightContext.context := by
        rcases argument with ⟨identifier, block, argumentEq, lookup, -, read⟩ |
            ⟨identifier, argumentEq, lookup⟩ <;>
          (try simp only at argumentEq) <;> subst argumentEq
        · exact ⟨.lvalue (.local lookup) read, rfl⟩
        · exact ⟨.temp lookup, rfl⟩
      obtain ⟨evaluation, argumentType⟩ := argumentEvaluation
      obtain ⟨execution, -⟩ :=
        exists_papSetterExecution setting (.lvalue (.local targetLookup) targetRead) rfl
          evaluation (by rw [argumentType]; exact cast_objectPointer_self shape)
          (by simp at fits; omega) closure store
      have below :
          ∀ offset (chunk : Clight.MemoryChunk),
            offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
              stored.load chunk closureBlock offset = memory.load chunk closureBlock offset := by
        intro offset chunk bound
        exact Memory.State.load_store_other_same_block store
          (Or.inr (by simp [closureArgumentOffset] at bound ⊢ <;> omega))
      obtain ⟨finalMemory, set, rest⟩ :=
        ih restIndices (by simp at fits; omega)
          (closure.of_load_eq (below 4 .int32 (by simp [Memory.chunkSize]))
            (below 18 .int16Unsigned (by simp [Memory.chunkSize])))
          (by
            intro position bound
            rw [Memory.State.validAccess_store store]
            simpa [Nat.add_assoc, Nat.add_comm 1 position] using
              writable (position + 1) (by simp; omega))
          (by
            rw [← (Memory.State.store_agreesAt_of_ne targetDifferent store).dereferenceLocation]
            exact targetRead)
          (by simpa using valuesLength)
          (by
            intro entry value member
            obtain ⟨shape, argument⟩ :=
              arguments entry value (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member)
            refine ⟨shape, ?_⟩
            rcases argument with ⟨identifier, block, argumentEq, lookup, different, read⟩ |
                temporary
            · refine .inl ⟨identifier, block, argumentEq, lookup, different, ?_⟩
              rw [← (Memory.State.store_agreesAt_of_ne different store).dereferenceLocation]
              exact read
            · exact .inr temporary)
      refine ⟨finalMemory, ?_, fun functionEntry => ?_⟩
      · simp only [closureSetMemory, store, Option.bind_some]
        exact set
      · obtain ⟨rest⟩ := rest functionEntry
        exact ⟨.cons (fun _ _ => ⟨[], .refl _⟩) execution rest⟩

/--
In the concrete Clight model of `program`, for a runtime that includes the closure layer, the
lowered setter statements over the entries `surfaceArguments.zipIdx.zip loweredArguments` of a
partial-application let (as lowered by `lowerClosureSetEntries_zipIdx`) on the target variable `x`
of type `lean_object *` have a `PapSetterRuns` without setup, for every function entry, from
`memory` to the memory of
`closureSetMemory closureBlock 0 values memory`, for a list `values` of length
`surfaceArguments.length`, provided `loweredArguments` is at least as long as `surfaceArguments`,
`surfaceArguments.length ≤ numFixed`, the block `closureBlock` reads as a closure with `numFixed`
fixed arguments whose first `surfaceArguments.length` slots are writable, `x` reads the pointer to
`closureBlock`, and the argument of each entry holds the value at the same position of `values`
as in `exists_papSetterRuns`.
-/
theorem exists_papSetterRuns_zipIdx
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : PapSetterSetting certified program runtime header function locals)
    {targetIdentifier : Clight.Ident}
    {targetBlock closureBlock : Block}
    {numFixed : Nat}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {memory : Memory.State}
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetDifferent : targetBlock ≠ closureBlock)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ numFixed)
    (closure : ClosureHeaderRead memory closureBlock numFixed)
    (writable :
      ∀ position, position < surfaceArguments.length →
        memory.validAccess .int64 closureBlock (closureArgumentOffset position) .writable = true)
    (targetRead :
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory
          targetBlock Offset.zero .full =
        some (.pointer closureBlock Offset.zero))
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
            ∃ bits, value = .long bits) ∧
          ((∃ identifier block,
              entry.2 =
                  .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                locals identifier =
                  some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                block ≠ closureBlock ∧
                Memory.dereferenceLocation
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                    Offset.zero .full =
                  some value) ∨
            ∃ identifier,
              entry.2 =
                  .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                temps identifier = some value)) :
    ∃ finalMemory,
      closureSetMemory closureBlock 0 values memory = some finalMemory ∧
        ∀ functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime),
          Nonempty
            (PapSetterRuns header
              (.variable targetIdentifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
              (fun _ => []) functionEntry locals (surfaceArguments.zipIdx.zip loweredArguments)
              temps memory temps finalMemory) := by
  have count : (surfaceArguments.zipIdx.zip loweredArguments).length = surfaceArguments.length := by
    rw [List.length_zip, List.length_zipIdx, Nat.min_eq_left length]
  exact exists_papSetterRuns setting targetLookup targetDifferent (zipIdx_zip_indices length)
    (by omega) closure
    (by
      intro position bound
      rw [Nat.zero_add]
      exact writable position (by omega))
    targetRead (valuesLength.trans count.symm) arguments

/--
In the concrete Clight model of `program`, for a runtime that includes the closure layer, after
the allocator call `closureAllocationMemory` from `memory` with `numFixed` fixed arguments and the
assignment of the pointer to the fresh block `memory.nextBlock` into the block of the target
variable `x` of type `lean_object *` (the allocation statement of `exists_papAllocationExecution`),
the lowered setter statements over the entries `surfaceArguments.zipIdx.zip loweredArguments`
have a `PapSetterRuns` without setup, for every function entry, from the assigned memory to the
memory of
`closureSetMemory memory.nextBlock 0 values` of the assigned memory, for a list `values` of length
`surfaceArguments.length`, provided the block of `x` is valid in `memory`,
`loweredArguments` is at least as long as `surfaceArguments`, `surfaceArguments.length ≤
numFixed`, and the argument of each entry holds the value at the same position of `values`, a
pointer or a 64-bit integer, either as a `lean_object *` variable of the frame whose block is
valid in `memory`, differs from the block of `x` and reads that value in `memory`, or as a
`lean_object *` temporary bound to it.
-/
theorem exists_papSetterRuns_of_assign
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : PapSetterSetting certified program runtime header function locals)
    {targetIdentifier : Clight.Ident}
    {targetBlock : Block}
    {numFixed : Nat}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {memory allocatedMemory assignedMemory : Memory.State}
    {code : Value} {arity : Nat}
    (numFixedFit : numFixed < 2 ^ 16)
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetValid : memory.validBlock targetBlock)
    (allocated :
      closureAllocationMemory memory code arity numFixed = some allocatedMemory)
    (assigned :
      Memory.assign program.composites
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) allocatedMemory
        targetBlock Offset.zero .full (.pointer memory.nextBlock Offset.zero) assignedMemory)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ numFixed)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
            ∃ bits, value = .long bits) ∧
          ((∃ identifier block,
              entry.2 =
                  .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                locals identifier =
                  some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                memory.validBlock block ∧
                block ≠ targetBlock ∧
                Memory.dereferenceLocation
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                    Offset.zero .full =
                  some value) ∨
            ∃ identifier,
              entry.2 =
                  .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                temps identifier = some value)) :
    ∃ finalMemory,
      closureSetMemory memory.nextBlock 0 values assignedMemory = some finalMemory ∧
        ∀ functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime),
          Nonempty
            (PapSetterRuns header
              (.variable targetIdentifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
              (fun _ => []) functionEntry locals (surfaceArguments.zipIdx.zip loweredArguments)
              temps assignedMemory temps finalMemory) := by
  have targetFresh : targetBlock ≠ memory.nextBlock :=
    memory.validBlock_ne_nextBlock targetBlock targetValid
  have agreement : allocatedMemory.AgreesAt assignedMemory memory.nextBlock :=
    Memory.assignLocation_agreesAt_of_ne targetFresh.symm assigned
  have targetRead :
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) assignedMemory
          targetBlock Offset.zero .full =
        some (.pointer memory.nextBlock Offset.zero) :=
    Memory.assign_readback_of_canonical (chunk := .int64) rfl trivial assigned
  refine exists_papSetterRuns_zipIdx setting targetLookup targetFresh length fits
    ((ClosureHeaderRead.of_closureAllocationMemory allocated numFixedFit).of_load_eq
      (agreement.load .int32 4).symm (agreement.load .int16Unsigned 18).symm)
    ?_ targetRead valuesLength ?_
  · intro position bound
    rw [← agreement.validAccess]
    exact closureAllocationMemory_argumentWritable allocated (by omega)
  · intro entry value member
    obtain ⟨shape, argument⟩ := arguments entry value member
    refine ⟨shape, ?_⟩
    rcases argument with ⟨identifier, block, argumentEq, lookup, valid, different, read⟩ |
        temporary
    · refine .inl ⟨identifier, block, argumentEq, lookup,
        memory.validBlock_ne_nextBlock block valid, ?_⟩
      rw [← (Memory.assignLocation_agreesAt_of_ne different assigned).dereferenceLocation,
        ← (closureAllocationMemory_preservesExistingBlocks allocated).dereferenceLocation valid]
      exact read
    · exact .inr temporary

/--
The run `execution` of the allocation statement of a partial-application let from `memory`
allocates a fresh closure of the code pointer `code`:

* `allocated`: its allocator call is `closureAllocationMemory` from `memory` with arity `arity`
  and `count` fixed arguments, ending in the call memory of `execution`;
* `result`: the call returns the pointer to the fresh block `memory.nextBlock`;
* `destinationValid`: the block of the destination local is valid in `memory`.
-/
structure PapAllocationFresh
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name} {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {arity count : Nat}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory finalMemory : Memory.State}
    (execution :
      PapAllocationExecution header destination source arity count locals temps memory
        finalMemory)
    (code : Value) : Prop where
  allocated : closureAllocationMemory memory code arity count = some execution.callMemory
  result : execution.resultValue = .pointer memory.nextBlock Offset.zero
  destinationValid : memory.validBlock execution.block

/--
In the concrete Clight model of `program`, for a runtime that includes the closure layer, given a
run `execution` of the allocation statement of a partial-application let `let x := pap f ys` from
`memory` to `finalMemory` whose allocator call is `closureAllocationMemory` from `memory` with
`count` fixed arguments and returns the pointer to the fresh block `memory.nextBlock` (as provided
by `exists_papAllocationExecution`), the lowered setter statements over the entries
`surfaceArguments.zipIdx.zip loweredArguments` on the destination variable `x` of type
`lean_object *` have a `PapSetterRuns` without setup, for every function entry, from
`finalMemory` to the memory of
`closureSetMemory memory.nextBlock 0 values finalMemory`, for a list `values` of length
`surfaceArguments.length`, provided the block of `x` is valid in `memory` and the argument of each
entry holds the value at the same position of `values` as in `exists_papSetterRuns_of_assign`.
The runs use the temporaries `temps`, which need not be the temporaries `executionTemps` of
`execution`.
-/
theorem exists_papSetterRuns_of_papAllocationExecution
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : PapSetterSetting certified program runtime header function locals)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {arity count : Nat}
    {memory finalMemory : Memory.State}
    {code : Value}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {executionTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (execution :
      PapAllocationExecution header destination source arity count locals executionTemps memory
        finalMemory)
    (fresh : PapAllocationFresh execution code)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (countFit : count < 2 ^ 16)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ count)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
            ∃ bits, value = .long bits) ∧
          ((∃ identifier block,
              entry.2 =
                  .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                locals identifier =
                  some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                memory.validBlock block ∧
                block ≠ execution.block ∧
                Memory.dereferenceLocation
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                    Offset.zero .full =
                  some value) ∨
            ∃ identifier,
              entry.2 =
                  .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                temps identifier = some value)) :
    ∃ setMemory,
      closureSetMemory memory.nextBlock 0 values finalMemory = some setMemory ∧
        ∀ functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime),
          Nonempty
            (PapSetterRuns header
              (.variable destination.generatedLocal.binding.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
              (fun _ => []) functionEntry locals (surfaceArguments.zipIdx.zip loweredArguments)
              temps finalMemory temps setMemory) := by
  have lookup := execution.localLookup
  rw [destinationType] at lookup
  have cast := execution.castResult
  obtain ⟨allocatedMemory, callMemory⟩ :
      ∃ allocatedMemory : Memory.State, execution.callMemory = allocatedMemory := ⟨_, rfl⟩
  have allocated := fresh.allocated
  rw [callMemory] at allocated
  rw [fresh.result, destinationType, callMemory,
    cast_objectPointer_self (Or.inl ⟨memory.nextBlock, Offset.zero, rfl⟩)] at cast
  have converted : execution.convertedValue = .pointer memory.nextBlock Offset.zero :=
    (Option.some.inj cast).symm
  have assigned := execution.assignResult
  rw [destinationType, callMemory, converted] at assigned
  exact exists_papSetterRuns_of_assign setting countFit lookup fresh.destinationValid
    allocated assigned length fits valuesLength arguments

end LeanCodegen.CompCert.V318.Concrete.Closure

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/--
In a runtime that includes the closure layer, if `lean_alloc_closure(function, arity, numFixed)`
yields `allocatedMemory` from `memory` and a value is then assigned into a block `localBlock` that
is valid in `memory`, the external calls `lean_closure_set(x, i, targets[i])` with
`x = memory.nextBlock`, for `i` from `0` to `targets.length - 1 < numFixed`, run from the assigned
memory to the stores `closureSetMemory memory.nextBlock 0 targets` of the assigned memory.
-/
theorem Includes.setterCalls_of_assign
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {composites : CompositeEnvironment}
    {memory allocatedMemory assignedMemory : Memory.State}
    {function : Value} {arity numFixed : Nat}
    {type : Clight.CType} {localBlock : Block} {offset : Offset} {bitfield : Bitfield}
    {value : Value} {targets : List Value}
    (numFixedFit : numFixed < 2 ^ 16)
    (fits : targets.length ≤ numFixed)
    (allocated :
      closureAllocationMemory memory function arity numFixed = some allocatedMemory)
    (localValid : memory.validBlock localBlock)
    (assigned :
      Memory.assign composites type allocatedMemory localBlock offset bitfield value
        assignedMemory) :
    ∃ finalMemory,
      closureSetMemory memory.nextBlock 0 targets assignedMemory = some finalMemory ∧
        SetterCalls runtime memory.nextBlock 0 targets assignedMemory finalMemory := by
  have agreement : allocatedMemory.AgreesAt assignedMemory memory.nextBlock :=
    Memory.assignLocation_agreesAt_of_ne
      (memory.validBlock_ne_nextBlock localBlock localValid).symm assigned
  obtain ⟨finalMemory, set⟩ :=
    exists_closureSetMemory memory.nextBlock 0 targets assignedMemory (by
      intro position fitsPosition
      rw [Nat.zero_add, ← agreement.validAccess]
      exact closureAllocationMemory_argumentWritable allocated (by omega))
  refine ⟨finalMemory, set, includes.setterCalls numFixedFit ?_ ?_ (by simpa using fits) set⟩
  · rw [← agreement.load]
    exact closureAllocationMemory_headerRead allocated
  · rw [← agreement.load]
    exact closureAllocationMemory_fixedCountRead allocated

end LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer
