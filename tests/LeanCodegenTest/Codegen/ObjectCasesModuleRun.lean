/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify
import LeanCodegenTest.Codegen.ObjectCasesModule

/-!
# The generated closing theorem of `someByteIfEmpty`, on both branches

`someByteIfEmpty` here is the copy of `ObjectCasesModule.someByteIfEmpty`, equal to it by `rfl`:
an object `cases` on a `List Nat` parameter whose `[]` arm calls `someByte` of the same C file.
Lean keeps no impure LCNF of imported modules, so `certify_codegen` records the copy in this
module. On the shaped route over the module of `someByte` it gives the closing theorem
`someByteIfEmpty.codegen.refines : ShapedModuleCallRefines …`
(`Closing.Input.shapedModuleCallRefines_of_validateShaped`) and the data that theorem is stated
over. Every statement below is over that generated data: the declaration
`someByteIfEmpty.codegen.declaration` and its parameters, the shape context
`someByteIfEmpty.codegen.shapes`, the body `someByteIfEmpty.codegen.code`, the Clight function
`someByteIfEmpty.codegen.function`, and the program and runtime of the inline-closure header.

The generated data, by kernel evaluation:

* `params_eq`: the parameters are `xs.4`, a borrowed `tobj`, and `b.5`, a `UInt8`;
* `shapes_eq`: the shape context claims the constructor shape with the layouts of `List.nil` and
  `List.cons` for `_uniq.4` and no shape for any other local;
* `functionParameterTypes`: the C parameters are a `lean_object *` and a `uint8_t`.

The hand-written data of the retired `Closing.ShapedEntry` differs from this: parameters
`xs.1` and `b.2`, `xs` not borrowed, and the shape claimed for `_uniq.1`, with the same layouts.
`consEntry_of_shapes` takes the parameters and the shape context as arguments; the retired
statement is the `example` after it.

Each branch has a theorem that the entry premises hold, with no execution, and separate theorems
that the call runs:

* on `[]` (the tagged value `lean_box(0)`) and a byte `b`: `nilEntry` gives the premises;
  `nilCallRun` gives a `ClightCallRun` of the function returning the heap address `0`, which holds
  the `Option.some` object of `lean_box(b)` (claim level 1); `nilReturns_some` gives, from every
  memory, the steps of the call back to its caller with a pointer to a valid block holding the
  `m_rc` `1`, the header word of `Option.some`, the tag `1` and the field `lean_box(b)` (claim
  level 1);
* on a `List.cons` object at heap address `0` (with any two fields) and a byte `b`: `consEntry`
  gives the premises; `consCallRun` gives a `ClightCallRun` returning the tagged value `0`
  (`Option.none`, claim level 1); `consReturns_none` gives, from every memory related to the
  source state that holds the object, the steps of the call back to its caller with the word
  `lean_box(0)` (claim level 1); `consReturns_none_of_consMemory` drops the memory premise for
  fields `lean_box(head)` and `lean_box(tail)`: from every memory, the memory `consMemory` of
  `lean_alloc_ctor(1, 2, 0)` and the stores of the two fields holds the object
  (`consMemory_holds`) and is related to its source state (`consMemory_related`, an instance of
  `HeapImage.exists_stateRelation`), and the call on the pointer to it returns `lean_box(0)`
  (claim level 1). Heap images have object fields only and every image object has the reference
  count 1, so a cons cell with a field that points to another object is an image of more than
  one object, at a source address other than 0, and is not an instance of `consReturns_none`.

Neither branch is at claim level 3: no theorem relates the C result to the Lean value. The
`example`s at the end check the Lean values, `some b` on `[]` and `none` on a cons.

The `#guard_msgs` around `certify_codegen` pins that the command logs no error.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Simulation.Concrete.Heap

namespace LeanCodegenTest.Codegen.ObjectCasesModuleRun

/-- The copy of `ObjectCasesModule.someByte`. -/
@[noinline]
def someByte (b : UInt8) : Option UInt8 := some b

/-- The copy of `ObjectCasesModule.someByteIfEmpty`. -/
def someByteIfEmpty (xs : List Nat) (b : UInt8) : Option UInt8 :=
  match xs with
  | [] => someByte b
  | _ :: _ => none

example : someByte = ObjectCasesModule.someByte := rfl

example : someByteIfEmpty = ObjectCasesModule.someByteIfEmpty := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someByteIfEmpty

/-- The program of the C file of `someByteIfEmpty`, checked against the inline-closure header. -/
noncomputable abbrev program : CheckedProgram :=
  someByteIfEmpty.codegen.input.headerProgram someByteIfEmpty.codegen.inline_closure

/-- The runtime interface of the inline-closure header over `program`. -/
noncomputable abbrev runtime : Concrete.Runtime.Interface :=
  someByteIfEmpty.codegen.input.headerRuntime someByteIfEmpty.codegen.inline_closure

/-- The module of the closed calls of `someByteIfEmpty.codegen.refines`: the recorded
declaration of `someByte`. -/
noncomputable abbrev calleeModule : List (Decl .impure) :=
  [someByteIfEmpty.codegen.callee.LeanCodegenTest.Codegen.ObjectCasesModuleRun.someByte.input].map
    Closing.Input.declaration

/-! ## The generated data -/

/-- The parameters of the generated declaration of `someByteIfEmpty`: the borrowed object `xs.4`
and the byte `b.5`. -/
theorem params_eq :
    someByteIfEmpty.codegen.declaration.params.toList =
      [{ fvarId := uniqFVarId 4, binderName := .num `xs 4, type := tobj, borrow := true },
        { fvarId := uniqFVarId 5, binderName := .num `b 5, type := uint8, borrow := false }] := by
  kernel_rfl

/-- The generated shape context of `someByteIfEmpty` claims, for `xs.4`, the constructor shape
with the layouts (tag, object fields, machine-word fields, scalar bytes) of `List.nil` and
`List.cons`, and no shape for any other local. -/
theorem shapes_eq :
    someByteIfEmpty.codegen.shapes = fun localId =>
      cond (localId == uniqFVarId 4) (some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩])) none := by
  kernel_rfl

/-- The C types of the parameters of `someByteIfEmpty.codegen.function`: `lean_object *` and
`uint8_t`. -/
theorem functionParameterTypes :
    someByteIfEmpty.codegen.function.parameters.map Prod.snd =
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context, ScalarRow.uint8.ctype] := by
  kernel_rfl

/-! ## The source runs -/

/-- `List.cons`: the constructor with tag 1 and two object fields. -/
def consInfo : CtorInfo :=
  { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The source state of the nonempty branch: the `List.cons` object with the object fields
`head` and `tail` at address 0 of the empty state. -/
def consState (head tail : LeanCodegen.Runtime.Value) : LeanCodegen.Runtime.State :=
  (LeanCodegen.Runtime.State.empty.allocateConstructor consInfo [head, tail]).1

/-- The readback summaries of the closed calls of `calleeModule` at depth 1, the depth of the call
of `someByte`. -/
noncomputable abbrev summaries :=
  Source.Readback.closedSummaries calleeModule (Source.Claim.closeCallsSummaries calleeModule)
    Source.Model.enter Source.Model.leave 1

/-- On `[]` and the byte `b`, the parameters of the generated declaration bind in the frame
`Source.Model.enter` of the empty state, and the readback denotation of the generated body from
there returns the heap address `0`, which holds the `Option.some` object of `lean_box(b)`. -/
theorem nilDenote (b : UInt8) :
    ((bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule))
          someByteIfEmpty.codegen.declaration.params.toList [.tagged 0, .scalar (.uint8 b)]
          (Source.Model.enter LeanCodegen.Runtime.State.empty)).bind fun entryState =>
        (Source.Readback.denote summaries someByteIfEmpty.codegen.code
          Source.Readback.JoinDen.empty entryState).map
            fun outcome => (outcome.1, outcome.2.heap 0)) =
      some (.heap 0,
        some (LeanCodegen.Runtime.HeapObject.initialConstructor someInfo [.tagged b.toNat])) := by
  rfl

/-- On the address `0` of the `List.cons` object of `consState head tail` and the byte `b`, the
parameters of the generated declaration bind in the frame `Source.Model.enter` of that state, and
the readback denotation of the generated body from there returns the tagged value `0`
(`Option.none`). -/
theorem consDenote (head tail : LeanCodegen.Runtime.Value) (b : UInt8) :
    ((bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule))
          someByteIfEmpty.codegen.declaration.params.toList [.heap 0, .scalar (.uint8 b)]
          (Source.Model.enter
            (LeanCodegen.Runtime.State.empty.allocateConstructor consInfo [head, tail]).1)).bind
        fun entryState =>
        (Source.Readback.denote summaries someByteIfEmpty.codegen.code
          Source.Readback.JoinDen.empty entryState).map (·.1)) =
      some (.tagged 0) := by
  rfl


/-- The body of the declaration of `calleeModule` has lexically scoped join points. -/
theorem calleeJoinsScoped :
    ∀ d ∈ calleeModule, ∀ body, d.value = .code body → Source.Guard.scopedOk [] body = true :=
  Source.Claim.joinsScoped_of_bodiesScopedCheck (by decide +kernel)

/-- A readback denotation of `someByteIfEmpty.codegen.code` under `summaries` is a run of the
body in the model of the closed calls of `calleeModule` (`Readback.denote_sound`). -/
theorem exec_of_denote {entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (denoted :
      Source.Readback.denote summaries someByteIfEmpty.codegen.code Source.Readback.JoinDen.empty
        entryState = some (result, bodyState)) :
    Exec (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule)) JoinEnv.empty
      entryState someByteIfEmpty.codegen.code (.returned result bodyState) :=
  Source.Readback.denote_sound (σ := summaries)
    (c := (Source.Model.prims.closeCalls calleeModule).call)
    (fun _ _ _ _ h =>
      Source.Model.literal?_iff.1 (by erw [Source.Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => Source.Claim.closeCallsSummaries_sound calleeJoinsScoped 1 h)
    (Source.Guard.scopedOk_sound [] _ (by decide +kernel))
    (Source.Readback.JoinsRealize.nil _ _ _) denoted

/-! ## The entry premises -/

/-- **The entry premises of `someByteIfEmpty.codegen.refines` hold on `[]` (no execution).** The
arguments `lean_box(0)` (the tagged value `0` of `[]`) and the byte `b` have the generated types of
the parameters of `someByteIfEmpty.codegen.declaration`, and the shapes that
`someByteIfEmpty.codegen.shapes` claims in the empty heap; the objects of the empty state lie below
its allocation frontier; and the parameters bind to the arguments in the frame
`Source.Model.enter` of the empty state, in the model of the closed calls of every module `P`. -/
theorem nilEntry (b : UInt8) :
    ParametersTyped someByteIfEmpty.codegen.declaration.params.toList
        [.tagged 0, .scalar (.uint8 b)] ∧
      ParametersShaped someByteIfEmpty.codegen.shapes LeanCodegen.Runtime.State.empty.heap
        someByteIfEmpty.codegen.declaration.params.toList [.tagged 0, .scalar (.uint8 b)] ∧
      LeanCodegen.Runtime.State.empty.HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P))
          someByteIfEmpty.codegen.declaration.params.toList [.tagged 0, .scalar (.uint8 b)]
          (Source.Model.enter LeanCodegen.Runtime.State.empty) = some entryState := by
  have typed : ParametersTyped someByteIfEmpty.codegen.declaration.params.toList
      [.tagged 0, .scalar (.uint8 b)] := by
    rw [params_eq]
    exact .cons (.tagged _ _ rfl) (.cons (.scalar _) .nil)
  have shaped : ParametersShaped someByteIfEmpty.codegen.shapes
      LeanCodegen.Runtime.State.empty.heap someByteIfEmpty.codegen.declaration.params.toList
      [.tagged 0, .scalar (.uint8 b)] := by
    rw [params_eq]
    exact ⟨Shaped.tagged_zero _ _, Shaped.none _ _, trivial⟩
  exact ⟨typed, shaped, (fun _ _ found => nomatch found), fun _ => typed.bindParams_exists _⟩

/-- **The entry premises on a `List.cons` object of the heap, for every parameter list of the
form of `someByteIfEmpty` (no execution).** Let `xs` be a parameter of type `tobj`, `b` one of type
`UInt8`, and `shapes` claim for `xs` the constructor shape with the layouts of `List.nil` and
`List.cons` and no shape for `b`. The arguments `.heap 0` (the address of the `List.cons` object of
`consState head tail`) and the byte `byte` have the generated types of `[xs, b]` and the shapes
`shapes` claims in the heap of `consState head tail`, the object matching the layout of
`List.cons`; the objects of `consState head tail` lie below its allocation frontier; and the
parameters bind to the arguments in the frame `Source.Model.enter (consState head tail)`, in the
model of the closed calls of every module `P`. -/
theorem consEntry_of_shapes {xs b : Param .impure} (xsType : xs.type = tobj)
    (bType : b.type = uint8) {shapes : ShapeContext}
    (xsShape : shapes xs.fvarId = some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]))
    (bShape : shapes b.fvarId = none) (head tail : LeanCodegen.Runtime.Value) (byte : UInt8) :
    ParametersTyped [xs, b] [.heap 0, .scalar (.uint8 byte)] ∧
      ParametersShaped shapes (consState head tail).heap [xs, b] [.heap 0, .scalar (.uint8 byte)] ∧
      (consState head tail).HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P)) [xs, b]
          [.heap 0, .scalar (.uint8 byte)] (Source.Model.enter (consState head tail)) =
            some entryState := by
  have typed : ParametersTyped [xs, b] [.heap 0, .scalar (.uint8 byte)] :=
    .cons (.heap _ _ (by rw [xsType]; rfl)) (.cons (by rw [bType]; exact .scalar _) .nil)
  have shaped :
      ParametersShaped shapes (consState head tail).heap [xs, b]
        [.heap 0, .scalar (.uint8 byte)] := by
    refine ⟨?_, ?_, trivial⟩
    · rw [xsShape]
      exact Shaped.of_holds
        (.constructorHeap _ 0 _ rfl ⟨1, 2, 0, 0⟩ (.tail _ (.head _))
          ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩)
    · rw [bShape]
      exact Shaped.none _ _
  exact ⟨typed, shaped,
    LeanCodegen.Runtime.State.empty.allocate_heapBelowNext _ (fun _ _ found => nomatch found),
    fun _ => typed.bindParams_exists _⟩

/- The statement of the retired `Closing.ShapedEntry.entry`, its definitions `parameters`,
`shapes` and `consSource` unfolded: `consEntry_of_shapes` at the hand-written parameters `xs.1`
and `b.2` and shape context, the object of `[3]` and the byte `7`. -/
example :
    ParametersTyped
        [{ fvarId := uniqFVarId 1, binderName := .num `xs 1, type := tobj, borrow := false },
          { fvarId := uniqFVarId 2, binderName := .num `b 2, type := uint8, borrow := false }]
        [(LeanCodegen.Runtime.State.empty.allocateConstructor consInfo [.tagged 3, .tagged 0]).2,
          .scalar (.uint8 7)] ∧
      ParametersShaped
        (fun localId =>
          cond (localId == uniqFVarId 1) (some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩])) none)
        (LeanCodegen.Runtime.State.empty.allocateConstructor consInfo
          [.tagged 3, .tagged 0]).1.heap
        [{ fvarId := uniqFVarId 1, binderName := .num `xs 1, type := tobj, borrow := false },
          { fvarId := uniqFVarId 2, binderName := .num `b 2, type := uint8, borrow := false }]
        [(LeanCodegen.Runtime.State.empty.allocateConstructor consInfo [.tagged 3, .tagged 0]).2,
          .scalar (.uint8 7)] ∧
      (LeanCodegen.Runtime.State.empty.allocateConstructor consInfo
        [.tagged 3, .tagged 0]).1.HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P))
          [{ fvarId := uniqFVarId 1, binderName := .num `xs 1, type := tobj, borrow := false },
            { fvarId := uniqFVarId 2, binderName := .num `b 2, type := uint8, borrow := false }]
          [(LeanCodegen.Runtime.State.empty.allocateConstructor consInfo [.tagged 3, .tagged 0]).2,
            .scalar (.uint8 7)]
          (Source.Model.enter
            (LeanCodegen.Runtime.State.empty.allocateConstructor consInfo
              [.tagged 3, .tagged 0]).1) =
            some entryState :=
  consEntry_of_shapes rfl rfl rfl rfl (.tagged 3) (.tagged 0) 7

/-- **The entry premises of `someByteIfEmpty.codegen.refines` hold on a `List.cons` object of the
heap (no execution).** The arguments `.heap 0` (the address of the `List.cons` object of
`consState head tail`) and the byte `b` have the generated types of the parameters of
`someByteIfEmpty.codegen.declaration`, and the shapes that `someByteIfEmpty.codegen.shapes` claims
in the heap of `consState head tail`; the objects of that state lie below its allocation frontier;
and the parameters bind to the arguments in the frame `Source.Model.enter (consState head tail)`,
in the model of the closed calls of every module `P`: `consEntry_of_shapes` at the generated
data. -/
theorem consEntry (head tail : LeanCodegen.Runtime.Value) (b : UInt8) :
    ParametersTyped someByteIfEmpty.codegen.declaration.params.toList
        [.heap 0, .scalar (.uint8 b)] ∧
      ParametersShaped someByteIfEmpty.codegen.shapes (consState head tail).heap
        someByteIfEmpty.codegen.declaration.params.toList [.heap 0, .scalar (.uint8 b)] ∧
      (consState head tail).HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P))
          someByteIfEmpty.codegen.declaration.params.toList [.heap 0, .scalar (.uint8 b)]
          (Source.Model.enter (consState head tail)) = some entryState := by
  rw [params_eq]
  exact consEntry_of_shapes rfl rfl rfl rfl head tail b

/-! ## The runs of the generated C function -/

/-- **The call of the generated C function of `someByteIfEmpty` on `[]` returns `some b` (claim
level 1).** For the byte `b`, there is a final source state `bodyState` whose heap holds at address
`0` the `Option.some` object of `lean_box(b)`, with a `ClightCallRun` of
`someByteIfEmpty.codegen.function` on the arguments `lean_box(0)` and `b` from the empty source
state to `Source.Model.leave` of it, returning the heap address `0`, in the concrete Clight model
of the program and runtime of the inline-closure header: `someByteIfEmpty.codegen.refines` at the
entry premises `nilEntry` and the run of the body that `nilDenote` reads back. -/
theorem nilCallRun (b : UInt8) :
    ∃ bodyState : LeanCodegen.Runtime.State,
      bodyState.heap 0 =
          some (LeanCodegen.Runtime.HeapObject.initialConstructor someInfo [.tagged b.toNat]) ∧
        ClightCallRun program runtime Program.GeneratedMainInlineHeader.identifiers.projection
          someByteIfEmpty.codegen.function
          (GeneratedValueType · someByteIfEmpty.codegen.declaration.type)
          [.tagged 0, .scalar (.uint8 b)] LeanCodegen.Runtime.State.empty
          (Source.Model.leave LeanCodegen.Runtime.State.empty bodyState) (.heap 0) := by
  obtain ⟨entryState, bound, denoted⟩ := Option.bind_eq_some_iff.1 (nilDenote b)
  obtain ⟨⟨result, bodyState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 denoted
  obtain ⟨rfl, heap⟩ := Prod.mk.inj same
  obtain ⟨typed, shaped, below, _⟩ := nilEntry b
  exact ⟨bodyState, heap,
    someByteIfEmpty.codegen.refines _ _ _ _ _ typed shaped below bound (exec_of_denote denoted)⟩

/-- **The call of the generated C function of `someByteIfEmpty` on a `List.cons` object returns
`none` (claim level 1).** For every pair of fields `head`, `tail` and byte `b`, there is a final
source state `bodyState` with a `ClightCallRun` of `someByteIfEmpty.codegen.function` on the
address `0` of the `List.cons` object of `consState head tail` and `b`, from that state to
`Source.Model.leave` of it, returning the tagged value `0` (`Option.none`), in the concrete Clight
model of the program and runtime of the inline-closure header:
`someByteIfEmpty.codegen.refines` at the entry premises `consEntry` and the run of the body that
`consDenote` reads back. -/
theorem consCallRun (head tail : LeanCodegen.Runtime.Value) (b : UInt8) :
    ∃ bodyState : LeanCodegen.Runtime.State,
      ClightCallRun program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        someByteIfEmpty.codegen.function
        (GeneratedValueType · someByteIfEmpty.codegen.declaration.type)
        [.heap 0, .scalar (.uint8 b)] (consState head tail)
        (Source.Model.leave (consState head tail) bodyState) (.tagged 0) := by
  obtain ⟨entryState, bound, denoted⟩ := Option.bind_eq_some_iff.1 (consDenote head tail b)
  obtain ⟨⟨result, bodyState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 denoted
  cases same
  obtain ⟨typed, shaped, below, _⟩ := consEntry head tail b
  exact ⟨bodyState,
    someByteIfEmpty.codegen.refines _ _ _ _ _ typed shaped below bound (exec_of_denote denoted)⟩

section Returns

open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC.RuntimeRefinement

/-- **The call of the generated C function of `someByteIfEmpty` on `[]` returns a pointer to
`some b`, from every memory (claim level 1).** For every byte `b`, memory, and caller frame
(function, locals, temporaries, continuation and result temporary), the call of
`someByteIfEmpty.codegen.function` on the words `lean_box(0)` and `b` takes Clight1 steps back to
the caller with the result temporary set to a pointer to the start of a block that is valid in the
final memory, whose `int` at byte 0 (`m_rc`) reads `1`, whose 32-bit word at byte 4 reads
`0x01010010` (`optionSome_header`), whose packed header tag reads `1`, the constructor index of
`Option.some`, and whose object field `0` holds `lean_box(b)`. This is `nilCallRun` at the empty
source heap, related to every memory (`AllocationStateRelation.ofEmptyHeap`), read through the
heap relation of the final state. -/
theorem nilReturns_some (b : UInt8) (memory : Memory.State) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ block finalMemory traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal someByteIfEmpty.codegen.function)
          [.long (taggedWord 0), scalarValue (.uint8 b)]
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary (.pointer block Offset.zero)) finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int 1) ∧
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord b.toNat)) := by
  obtain ⟨bodyState, heap, run⟩ := nilCallRun b
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, _, _, stateRelated,
      valueRelated, _⟩ :=
    run (fun _ => False) (BlockAllocation.entry memory.nextBlock) memory _ caller callerLocals
      callerTemps continuation temporary (AllocationStateRelation.ofEmptyHeap rfl rfl)
      (fun _ reserved => reserved.elim)
      (Source.Claim.argumentsRelation_immediates _ [.tagged 0, .scalar (.uint8 b)]
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨Nat.two_pow_pos _, trivial⟩))
      (by
        rw [functionParameterTypes]
        exact .cons rfl
          (.cons (Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
            (ScalarRow.canonical (scalar := .uint8 b) (row := .uint8) rfl)) .nil))
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
  have constructor := stateRelated.constructors 0 _ [.tagged b.toNat] [] [] heap rfl
  obtain ⟨fieldValue, fieldRelated, fieldRead⟩ :=
    constructor.layout.objectFieldRead 0 (.tagged b.toNat) rfl
  cases fieldRelated
  obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
  have singleThreaded : LeanCodegen.Runtime.RefCount.Encodes (.singleThreaded 1) rc := encodes
  have rc_eq : rc = 1 := Int32.toInt_inj.mp (by simpa using singleThreaded.2)
  subst rc_eq
  have one_eq : (1 : Int32).toUInt32 = 1 := by decide
  rw [one_eq] at rcRead
  exact ⟨_, finalMemory, traces, steps, constructor.layout.validBlock, rcRead,
    (by
      rw [← optionSome_header]
      exact constructor.headerRead.headerWordRead),
    constructor.layout.tagRead, fieldRead⟩

/-- **The call of the generated C function of `someByteIfEmpty` on a `List.cons` object returns
`lean_box(0)` (claim level 1).** For every pair of fields `head`, `tail`, byte `b`, reserved
blocks, block allocation `allocation` and memory related to `consState head tail` in it, with the
reserved blocks valid, and every caller frame, the call of `someByteIfEmpty.codegen.function` on
the pointer to the block of the object (`allocation.embedding 0`) and the word of `b` takes Clight1
steps back to the caller with the result temporary set to `lean_box(0)`, the word of `Option.none`:
`consCallRun`, with the result value read off its value relation. -/
theorem consReturns_none (head tail : LeanCodegen.Runtime.Value) (b : UInt8)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (related :
      AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection reserved
        allocation (consState head tail) memory)
    (valid : ∀ block, reserved block → memory.validBlock block) :
    ∃ finalMemory traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal someByteIfEmpty.codegen.function)
          [.pointer (allocation.embedding 0) Offset.zero, scalarValue (.uint8 b)]
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary (.long (taggedWord 0))) finalMemory) := by
  obtain ⟨bodyState, run⟩ := consCallRun head tail b
  have below : 0 < allocation.sourceNext :=
    related.heapAddressBelow (LeanCodegen.Runtime.State.empty.allocateConstructor_lookup _ _)
  obtain ⟨resultValue, finalMemory, _, traces, steps, _, _, _, valueRelated, _⟩ :=
    run reserved allocation memory _ caller callerLocals callerTemps continuation temporary
      related valid
      (.cons (EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩)
        (.cons ⟨valueRelation_scalarValue _ (.uint8 b), trivial⟩ .nil))
      (by
        rw [functionParameterTypes]
        exact .cons rfl
          (.cons (Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
            (ScalarRow.canonical (scalar := .uint8 b) (row := .uint8) rfl)) .nil))
  have representation := valueRelated.representation
  cases representation
  exact ⟨finalMemory, traces, steps⟩

/-- The heap image of one `List.cons` object, tag 1, with the object fields `lean_box(head)` and
`lean_box(tail)`. -/
def consImage (head tail : Nat) : HeapImage := [⟨1, [.tagged head, .tagged tail]⟩]

/-- The memory of `consImage head tail` built from `initialMemory`: the memory of
`lean_alloc_ctor(1, 2, 0)` in the block `initialMemory.nextBlock` followed by the stores of
`lean_box(head)` and `lean_box(tail)` at bytes 8 and 16 (`HeapImage.target`). -/
def consMemory (head tail : Nat) (initialMemory : Memory.State) : Memory.State :=
  ((consImage head tail).target initialMemory).1

/-- The image of a `List.cons` object is well-formed when both payloads fit `lean_box`. -/
theorem consImage_wellFormed {head tail : Nat}
    (headBound : head < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (tailBound : tail < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    (consImage head tail).WellFormed := by
  refine ⟨⟨(by decide : 1 ≤ LeanCodegen.RuntimeLimits.lean64.maxCtorTag),
    (by decide : 2 < LeanCodegen.RuntimeLimits.lean64.maxCtorFields), ?_⟩, trivial⟩
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact headBound
  · exact tailBound

/-- **The memory of a `List.cons` object is related to its source state.** For every two payloads
`head`, `tail` that fit `lean_box` and every initial memory, `consMemory head tail initialMemory`
is related to `consState (lean_box head) (lean_box tail)` in a world with no reserved block that
maps the object, at source address 0, to the block `initialMemory.nextBlock`:
`HeapImage.exists_stateRelation` on `consImage head tail`, whose source state is
`consState (lean_box head) (lean_box tail)` by `rfl`. -/
theorem consMemory_related {head tail : Nat}
    (headBound : head < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (tailBound : tail < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    ∃ allocation : BlockAllocation,
      AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection
          (fun _ => False) allocation (consState (.tagged head) (.tagged tail))
          (consMemory head tail initialMemory) ∧
        allocation.embedding 0 = initialMemory.nextBlock := by
  obtain ⟨allocation, related, values⟩ :=
    HeapImage.exists_stateRelation Program.GeneratedMainInlineHeader.identifiers.projection
      (consImage head tail) (consImage_wellFormed headBound tailBound) initialMemory
  obtain ⟨_, pointer⟩ := EmbeddedValueRelation.heap_iff.mp (values (.ref 0) Nat.one_pos)
  have pointer : Value.pointer initialMemory.nextBlock Offset.zero =
      .pointer (allocation.embedding 0) Offset.zero := pointer
  exact ⟨allocation, { related with avoidsReserved := fun _ _ reserved => reserved },
    (Value.pointer.inj pointer).1.symm⟩

/-- The header word of `List.cons` is `0x01020018`: `m_tag = 1`, `m_other = 2`, and
`m_cs_sz = 24`. -/
theorem cons_header : packedConstructorHeader 1 2 (constructorBlockBytes 2 0 0) = 0x01020018 := by
  have blockBytes : constructorBlockBytes 2 0 0 = 24 := rfl
  rw [blockBytes]
  decide

/-- **The memory `consMemory head tail initialMemory` holds the `List.cons` object of
`lean_box(head)` and `lean_box(tail)`.** For every two payloads that fit `lean_box` and every
initial memory, the block `initialMemory.nextBlock` is valid, its `int` at byte 0 (`m_rc`) reads
`1`, its 32-bit word at byte 4 reads `0x01020018` (`cons_header`), its packed header tag reads `1`,
the constructor index of `List.cons`, and its object fields `0` and `1` hold `lean_box(head)` and
`lean_box(tail)`: the heap relation of `consMemory_related` at the object. -/
theorem consMemory_holds {head tail : Nat}
    (headBound : head < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (tailBound : tail < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    (consMemory head tail initialMemory).validBlock initialMemory.nextBlock ∧
      (consMemory head tail initialMemory).load .int32 initialMemory.nextBlock 0 =
        some (.int 1) ∧
      (consMemory head tail initialMemory).load .int32 initialMemory.nextBlock 4 =
        some (.int 0x01020018) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType (consMemory head tail initialMemory)
        initialMemory.nextBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int 1) ∧
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
        (consMemory head tail initialMemory) initialMemory.nextBlock
        (Layout.constructorObjectFieldOffset 0) .full (.long (taggedWord head)) ∧
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType
          Program.GeneratedMainInlineHeader.identifiers.projection)
        (consMemory head tail initialMemory) initialMemory.nextBlock
        (Layout.constructorObjectFieldOffset 1) .full (.long (taggedWord tail)) := by
  obtain ⟨allocation, related, block_eq⟩ := consMemory_related headBound tailBound initialMemory
  have constructor := related.constructors 0 _ [.tagged head, .tagged tail] [] []
    (LeanCodegen.Runtime.State.empty.allocateConstructor_lookup _ _) rfl
  rw [block_eq] at constructor
  obtain ⟨headValue, headRelated, headRead⟩ :=
    constructor.layout.objectFieldRead 0 (.tagged head) rfl
  cases headRelated
  obtain ⟨tailValue, tailRelated, tailRead⟩ :=
    constructor.layout.objectFieldRead 1 (.tagged tail) rfl
  cases tailRelated
  obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
  have singleThreaded : LeanCodegen.Runtime.RefCount.Encodes (.singleThreaded 1) rc := encodes
  have rc_eq : rc = 1 := Int32.toInt_inj.mp (by simpa using singleThreaded.2)
  subst rc_eq
  have one_eq : (1 : Int32).toUInt32 = 1 := by decide
  rw [one_eq] at rcRead
  exact ⟨constructor.layout.validBlock, rcRead,
    (by
      rw [← cons_header]
      exact constructor.headerRead.headerWordRead),
    constructor.layout.tagRead, headRead, tailRead⟩

/-- **The call of the generated C function of `someByteIfEmpty` on a `List.cons` object returns
`lean_box(0)`, from every memory (claim level 1).** For every two payloads `head`, `tail` that fit
`lean_box`, byte `b`, initial memory and caller frame (function, locals, temporaries,
continuation and result temporary), the call of `someByteIfEmpty.codegen.function` on the pointer
to the start of the block `initialMemory.nextBlock` and the word of `b`, in the memory
`consMemory head tail initialMemory` that holds the `List.cons` object of `lean_box(head)` and
`lean_box(tail)` in that block (`consMemory_holds`), takes Clight1 steps back to the caller with
the result temporary set to `lean_box(0)`, the word of `Option.none`: `consReturns_none` in the
world of `consMemory_related`, with no reserved block. -/
theorem consReturns_none_of_consMemory {head tail : Nat}
    (headBound : head < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (tailBound : tail < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (b : UInt8) (initialMemory : Memory.State) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ finalMemory traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal someByteIfEmpty.codegen.function)
          [.pointer initialMemory.nextBlock Offset.zero, scalarValue (.uint8 b)]
          (.call (some temporary) caller callerLocals callerTemps continuation)
          (consMemory head tail initialMemory))
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary (.long (taggedWord 0))) finalMemory) := by
  obtain ⟨allocation, related, block_eq⟩ := consMemory_related headBound tailBound initialMemory
  rw [← block_eq]
  exact consReturns_none _ _ b _ allocation _ caller callerLocals callerTemps continuation
    temporary related fun _ reserved => reserved.elim

end Returns

/-! ## The Lean values -/

example (b : UInt8) : ObjectCasesModule.someByteIfEmpty [] b = some b := rfl

example (h : Nat) (t : List Nat) (b : UInt8) :
    ObjectCasesModule.someByteIfEmpty (h :: t) b = none := rfl

/--
info: #assert_axioms: checked 19, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms params_eq shapes_eq functionParameterTypes calleeJoinsScoped nilDenote consDenote
  exec_of_denote nilEntry consEntry_of_shapes consEntry nilCallRun consCallRun nilReturns_some
  consReturns_none consImage_wellFormed consMemory_related cons_header consMemory_holds
  consReturns_none_of_consMemory

end LeanCodegenTest.Codegen.ObjectCasesModuleRun
