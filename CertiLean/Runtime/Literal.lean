/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Model
public import Lean.Runtime

/-!
# Literals in the runtime model

The concrete semantics of literals. `smallNatBound` is the range of immediate
naturals on a target word, and `Lean64ImmediateNatContract` is the one opaque-FFI fact
linking `Lean.maxSmallNat` to that bound on the 64-bit runtime. UTF-8 facts bound the
length of a string by its byte size, and `stringRuntimeBytes`,
`HeapObject.initialString` and `HeapObject.initialMPZ` describe the objects created by
`lean_mk_string_unchecked` and by the big-number constructors of natural literals (in the C of
Lean 4.37, `lean_uint64_to_nat` below `2 ^ 64` and `lean_cstr_to_nat` from `2 ^ 64` on).

`LiteralEvaluation` has a rule for each `LitValue` constructor: immediate naturals and
unboxed scalars leave the state unchanged, while large naturals and strings allocate one
fresh object, which is valid (`HeapObject.initialMPZ_valid`, `HeapObject.initialString_valid`).
It is deterministic (`LiteralEvaluation.deterministic`). `LiteralRefinement` and
`Primitives.withConcreteLiteral` install it among the runtime primitives. In
`CertiLean.EmitC.Simulation`, `concreteLiteralEvaluation` turns a source literal step into
it, and `naturalImmediateSourceResult` gives the source result of an immediate natural.

Ground statics and persistent objects. `HeapObject.groundString` is the static string object
that Lean 4.37 prints for a ground string, with `m_rc = 0` (`uncounted`). `GroundStaticRead`
reads a simple ground declaration: the address of its uncounted static object, state unchanged;
`Primitives.withGroundStatics` answers the calls of those declarations with it.
`MarkPersistentStep`, `MarkPersistentRun` and `MarkPersistent` model the worklist loop of
`lean_mark_persistent`, which sets `m_rc = 0` on every object it reaches through constructors,
closures and arrays that are not yet persistent; the loop is deterministic and keeps a state
well formed. `LiteralEvaluation.markPersistent_string` marks the object of a string literal
persistent, which gives `HeapObject.groundString`.
`ClosedConstantRead` reads an extracted closed term through `lean_obj_once`: the first read runs
its initializer and marks the result persistent, a later read returns the stored value; the
result is persistent (`State.Persistent`, `ClosedConstantRead.persistent`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

/--
The number of immediate natural payloads supported by a target word.

The C runtime uses `SIZE_MAX >> 1` as its largest immediate natural, so the
immediate range is exactly the naturals below this bound.
-/
def smallNatBound (limits : RuntimeLimits) : Nat :=
  2 ^ (8 * limits.wordBytes - 1)

/-- On the 64-bit runtime `RuntimeLimits.lean64` the immediate-natural bound is `2 ^ 63`. -/
theorem smallNatBound_lean64 :
    smallNatBound RuntimeLimits.lean64 = 2 ^ 63 := by
  rfl

/--
The one opaque-FFI fact needed to connect Lean's explicit-boxing decision to
the 64-bit runtime representation.

`Lean.maxSmallNat` is implemented through the opaque external
`lean_max_small_nat`, while pinned `lean.h` defines the native boundary as
`SIZE_MAX >> 1`.  The kernel therefore cannot derive this equality by
unfolding `Lean.maxSmallNat`; a verified FFI/runtime link must provide it.
-/
structure Lean64ImmediateNatContract : Prop where
  maxSmallNat_succ :
    Lean.maxSmallNat + 1 =
      smallNatBound RuntimeLimits.lean64

namespace Lean64ImmediateNatContract

/--
The compiler's inclusive `maxSmallNat` test is exactly the runtime model's
exclusive immediate-natural bound.
-/
theorem small_iff
    (contract : Lean64ImmediateNatContract)
    (value : Nat) :
    value ≤ Lean.maxSmallNat ↔
      value < smallNatBound RuntimeLimits.lean64 := by
  have hboundary := contract.maxSmallNat_succ
  omega

end Lean64ImmediateNatContract

/-- Every UTF-8 character encoding contains at least one byte. -/
theorem Char.one_le_utf8Size (character : Char) :
    1 ≤ character.utf8Size := by
  dsimp only [Char.utf8Size]
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- UTF-8 code-point count is bounded by the number of encoded bytes. -/
theorem List.length_le_utf8Encode_size (characters : List Char) :
    characters.length ≤ characters.utf8Encode.size := by
  induction characters with
  | nil =>
      simp
  | cons character characters ih =>
      have hcharacter : 1 ≤ [character].utf8Encode.size := by
        rw [List.utf8Encode_singleton]
        simp only [List.size_toByteArray,
          String.length_utf8EncodeChar]
        exact
          CertiLean.Runtime.Char.one_le_utf8Size character
      rw [List.utf8Encode_cons, ByteArray.size_append]
      simp only [List.length_cons]
      simpa [Nat.add_comm] using Nat.add_le_add hcharacter ih

/-- The number of characters of a string is at most its UTF-8 byte size. -/
theorem String.length_le_utf8ByteSize (text : String) :
    text.length ≤ text.utf8ByteSize := by
  rw [← String.length_toList, ← String.size_toByteArray,
    ← String.utf8Encode_toList]
  exact List.length_le_utf8Encode_size text.toList

/-- The bytes stored by `lean_mk_string_unchecked`, including its terminator. -/
def stringRuntimeBytes (text : String) : List UInt8 :=
  text.toByteArray.data.toList ++ [0]

/-- `stringRuntimeBytes text` has `text.utf8ByteSize + 1` bytes: the UTF-8 bytes and a `0`. -/
@[simp]
theorem stringRuntimeBytes_length (text : String) :
    (stringRuntimeBytes text).length = text.utf8ByteSize + 1 := by
  simp [stringRuntimeBytes, ← String.size_toByteArray]

/-- Fresh string object created by `lean_mk_string_unchecked`. -/
def HeapObject.initialString (text : String) : HeapObject where
  header := {
    references := .singleThreaded 1
    tag := SpecialTag.string.encode
    other := 0
  }
  payload :=
    .string (text.utf8ByteSize + 1) (text.utf8ByteSize + 1)
      text.length (stringRuntimeBytes text)

/-- The fresh string object of `lean_mk_string_unchecked` is valid under any runtime limits. -/
theorem HeapObject.initialString_valid (text : String) :
    (HeapObject.initialString text).Valid limits := by
  have hlength : text.length ≤ text.utf8ByteSize + 1 := by
    exact Nat.le_trans (String.length_le_utf8ByteSize text)
      (Nat.le_add_right text.utf8ByteSize 1)
  simp [HeapObject.Valid, HeapObject.initialString, RefCount.Live,
    stringRuntimeBytes_length, hlength]

/-- Fresh arbitrary-precision natural object created by `lean_uint64_to_nat` or
`lean_cstr_to_nat` for a natural literal above the immediate range. -/
def HeapObject.initialMPZ (value : Nat) : HeapObject where
  header := {
    references := .singleThreaded 1
    tag := SpecialTag.mpz.encode
    other := 0
  }
  payload := .mpz (Int.ofNat value)

/-- The fresh arbitrary-precision natural object is valid under any runtime limits. -/
theorem HeapObject.initialMPZ_valid (value : Nat) :
    (HeapObject.initialMPZ value).Valid limits := by
  simp [HeapObject.Valid, HeapObject.initialMPZ, RefCount.Live]

/--
Concrete evaluation of every literal on the modeled C runtime.

Immediate naturals and unboxed scalars leave the state unchanged. Large
naturals and strings allocate one fresh runtime object.
-/
inductive LiteralEvaluation (limits : RuntimeLimits) :
    LitValue → State → State → Value → Prop where
  | natImmediate
      (hsmall : value < smallNatBound limits) :
      LiteralEvaluation limits (.nat value) state state (.tagged value)
  | natMPZ
      (hlarge : smallNatBound limits ≤ value) :
      LiteralEvaluation limits (.nat value) state
        (state.allocate (HeapObject.initialMPZ value)).1
        (state.allocate (HeapObject.initialMPZ value)).2
  | string :
      LiteralEvaluation limits (.str text) state
        (state.allocate (HeapObject.initialString text)).1
        (state.allocate (HeapObject.initialString text)).2
  | uint8 :
      LiteralEvaluation limits (.uint8 value) state state
        (.scalar (.uint8 value))
  | uint16 :
      LiteralEvaluation limits (.uint16 value) state state
        (.scalar (.uint16 value))
  | uint32 :
      LiteralEvaluation limits (.uint32 value) state state
        (.scalar (.uint32 value))
  | uint64 :
      LiteralEvaluation limits (.uint64 value) state state
        (.scalar (.uint64 value))
  | usize :
      LiteralEvaluation limits (.usize value) state state
        (.scalar (.usize value))

/--
Literal evaluation is deterministic: two evaluations of the same literal from the same state end in
the same state with the same result.
-/
theorem LiteralEvaluation.deterministic
    (hleft : LiteralEvaluation limits literal state leftState leftResult)
    (hright : LiteralEvaluation limits literal state rightState rightResult) :
    leftState = rightState ∧ leftResult = rightResult := by
  cases hleft with
  | natImmediate hsmall =>
      cases hright with
      | natImmediate =>
          exact ⟨rfl, rfl⟩
      | natMPZ hlarge =>
          exact (Nat.not_lt_of_ge hlarge hsmall).elim
  | natMPZ hlarge =>
      cases hright with
      | natImmediate hsmall =>
          exact (Nat.not_lt_of_ge hlarge hsmall).elim
      | natMPZ =>
          exact ⟨rfl, rfl⟩
  | string | uint8 | uint16 | uint32 | uint64 | usize =>
      cases hright
      exact ⟨rfl, rfl⟩

/--
The literal primitive agrees with the concrete runtime relation on the same
input, states, and result.
-/
def LiteralRefinement
    (primitives : Primitives) (limits : RuntimeLimits) : Prop :=
  ∀ literal state state' result,
    primitives.literal literal state state' result →
      LiteralEvaluation limits literal state state' result

/-- Replace only the literal primitive by the concrete runtime relation. -/
def Primitives.withConcreteLiteral
    (primitives : Primitives) (limits : RuntimeLimits) : Primitives :=
  { primitives with
    literal := LiteralEvaluation limits }

/-- `primitives.withConcreteLiteral limits` satisfies `LiteralRefinement` for `limits`. -/
theorem withConcreteLiteral_refines
    (primitives : Primitives) (limits : RuntimeLimits) :
    LiteralRefinement (primitives.withConcreteLiteral limits) limits := by
  intro literal state state' result heval
  exact heval

/-! ### Ground statics and persistent objects -/

/--
The static `lean_string_object` that `emitGroundDecl` of Lean 4.37 prints for a ground string
`text`: the object of `lean_mk_string_unchecked` (`HeapObject.initialString`) with `m_rc = 0`,
which the runtime reads as persistent (`lean_is_persistent`), so its count is `uncounted`.
-/
def HeapObject.groundString (text : String) : HeapObject :=
  (HeapObject.initialString text).withReferences .uncounted

/-- The static ground string object has the count `uncounted` (`m_rc = 0`). -/
@[simp]
theorem HeapObject.groundString_references (text : String) :
    (HeapObject.groundString text).header.references = .uncounted :=
  rfl

/-- The static ground string object is valid under any runtime limits. -/
theorem HeapObject.groundString_valid (text : String) :
    (HeapObject.groundString text).Valid limits :=
  HeapObject.withReferences_valid _ _ (HeapObject.initialString_valid text) trivial

/--
`GroundStaticRead statics name arguments state state' result` is the value of the reference
`((lean_object*)(name))` that `emitLeanFunReference` of Lean 4.37 prints for a simple ground
declaration `name`, which takes no arguments. `statics name` is the address of its static
object. The object is uncounted (`m_rc = 0`), the state is unchanged and the result is the
address.
-/
inductive GroundStaticRead (statics : Name → Option Address) :
    Name → List Value → State → State → Value → Prop where
  | read {name : Name} {address : Address} {state : State} {object : HeapObject}
      (static : statics name = some address)
      (lookup : state.heap address = some object)
      (uncounted : object.header.references = .uncounted) :
      GroundStaticRead statics name [] state state (.heap address)

/-- A ground static read has one result and leaves the state unchanged. -/
theorem GroundStaticRead.deterministic {statics : Name → Option Address} {name : Name}
    {arguments : List Value} {state leftState rightState : State} {leftResult rightResult : Value}
    (left : GroundStaticRead statics name arguments state leftState leftResult)
    (right : GroundStaticRead statics name arguments state rightState rightResult) :
    leftState = rightState ∧ leftResult = rightResult := by
  cases left with
  | read static _ _ =>
      cases right with
      | read static' _ _ =>
          rw [static] at static'
          cases static'
          exact ⟨rfl, rfl⟩

/--
A ground static read returns the address of an uncounted object of the unchanged state, with no
arguments.
-/
theorem GroundStaticRead.uncounted {statics : Name → Option Address} {name : Name}
    {arguments : List Value} {state state' : State} {result : Value}
    (read : GroundStaticRead statics name arguments state state' result) :
    state' = state ∧ arguments = [] ∧ ∃ address object, statics name = some address ∧
      result = .heap address ∧ state.heap address = some object ∧
      object.header.references = .uncounted := by
  cases read with
  | read static lookup uncounted => exact ⟨rfl, rfl, _, _, static, rfl, lookup, uncounted⟩

/--
The primitives `primitives` with the calls of the simple ground declarations of `statics` (those
with an address) answered by `GroundStaticRead` and every other call by `primitives.call`.
-/
def Primitives.withGroundStatics (primitives : Primitives) (statics : Name → Option Address) :
    Primitives :=
  { primitives with
    call := fun name arguments state state' result =>
      if (statics name).isSome then GroundStaticRead statics name arguments state state' result
      else primitives.call name arguments state state' result }

/-- Under `withGroundStatics`, a name without a static address is a call of `primitives`. -/
theorem Primitives.withGroundStatics_call_other {primitives : Primitives}
    {statics : Name → Option Address} {name : Name} (other : statics name = none)
    (arguments : List Value) (state state' : State) (result : Value) :
    (primitives.withGroundStatics statics).call name arguments state state' result ↔
      primitives.call name arguments state state' result := by
  simp [Primitives.withGroundStatics, other]

/--
The objects that `lean_mark_persistent` of Lean 4.37 pushes on its worklist when it marks an
object, in field order, read from the machine code of `lean_mark_persistent` in `object.cpp.o` of
`lib/lean/libleanrt.a` (`object.cpp` is not installed): the `m_other` object fields of a
constructor, the `m_num_fixed` fixed arguments of a closure, the `m_size` elements of an array,
the value of a finished task (`lean_task_get`), and nothing for scalar arrays, strings and natural
numbers. The other kinds have no rule. For an unfinished task the walk waits until another thread
has computed its value, and a thunk, a reference or a promise can change after the walk.
-/
def Payload.persistentChildren? : Payload → Option (List Value)
  | .constructor objectFields _ _ => some objectFields
  | .closure _ _ fixedArgs => some fixedArgs
  | .array _ _ elements => some elements
  | .task (.finished value) => some [value]
  | .scalarArray .. | .string .. | .mpz _ => some []
  | .promise _ | .thunk .. | .task _ | .ref _ | .external .. | .structArray | .reserved => none

/--
One iteration of the worklist loop of `lean_mark_persistent` (Lean 4.37, `object.cpp`); the head
of the list is the top of the runtime's stack. A tagged word is popped. An object with
`m_rc = 0` (`uncounted`) is popped unchanged. Any other object gets `m_rc = 0` and its children
(`Payload.persistentChildren?`) are pushed in field order, so the last field is on top.
-/
inductive MarkPersistentStep : List Value → State → List Value → State → Prop where
  | tagged (payload : Nat) (rest : List Value) (state : State) :
      MarkPersistentStep (.tagged payload :: rest) state rest state
  | persistent {address : Address} {rest : List Value} {state : State} {object : HeapObject}
      (lookup : state.heap address = some object)
      (uncounted : object.header.references = .uncounted) :
      MarkPersistentStep (.heap address :: rest) state rest state
  | mark {address : Address} {rest children : List Value} {state : State} {object : HeapObject}
      (lookup : state.heap address = some object)
      (counted : object.header.references ≠ .uncounted)
      (pushed : object.payload.persistentChildren? = some children) :
      MarkPersistentStep (.heap address :: rest) state (children.reverse ++ rest)
        (state.replaceObject address (object.withReferences .uncounted))

/-- Reflexive-transitive execution of the worklist loop of `lean_mark_persistent`. -/
inductive MarkPersistentRun : List Value → State → List Value → State → Prop where
  | refl (worklist : List Value) (state : State) : MarkPersistentRun worklist state worklist state
  | tail {worklist worklist' worklist'' : List Value} {state state' state'' : State}
      (step : MarkPersistentStep worklist state worklist' state')
      (rest : MarkPersistentRun worklist' state' worklist'' state'') :
      MarkPersistentRun worklist state worklist'' state''

/-- `lean_mark_persistent(value)` from `state` ends in `state'`: its loop empties the worklist. -/
def MarkPersistent (value : Value) (state state' : State) : Prop :=
  MarkPersistentRun [value] state [] state'

/-- One iteration of the loop keeps a state well formed. -/
theorem MarkPersistentStep.preserves_wellFormed {worklist worklist' : List Value}
    {state state' : State} (step : MarkPersistentStep worklist state worklist' state')
    (wellFormed : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases step with
  | tagged | persistent => exact wellFormed
  | mark lookup _ _ =>
      exact State.replaceObject_wellFormed _ _ _ _ wellFormed lookup
        (HeapObject.withReferences_valid _ _ (wellFormed.validObjects _ _ lookup) trivial)

/-- A run of the loop keeps a state well formed. -/
theorem MarkPersistentRun.preserves_wellFormed {worklist worklist' : List Value}
    {state state' : State} (run : MarkPersistentRun worklist state worklist' state')
    (wellFormed : state.WellFormed limits) :
    state'.WellFormed limits := by
  induction run with
  | refl => exact wellFormed
  | tail step _ ih => exact ih (step.preserves_wellFormed wellFormed)

/--
A string literal followed by `lean_mark_persistent` of its result ends with the static ground
string of `emitGroundDecl` (`HeapObject.groundString`, `m_rc = 0`) at the address of the result.
-/
theorem LiteralEvaluation.markPersistent_string {limits : RuntimeLimits} {text : String}
    {state state' : State} {result : Value}
    (evaluation : LiteralEvaluation limits (.str text) state state' result) :
    result = .heap state.next ∧
      MarkPersistent result state'
        (state'.replaceObject state.next (HeapObject.groundString text)) := by
  cases evaluation
  have lookup : (state.allocate (HeapObject.initialString text)).1.heap state.next =
      some (HeapObject.initialString text) := by
    simp [State.allocate]
  exact ⟨rfl, .tail (.mark lookup (by simp [HeapObject.initialString]) rfl) (.refl _ _)⟩

/-! ### Closed constants -/

/--
`state.Persistent value`: if `value` is an address, it holds an object with `m_rc = 0`
(`uncounted`), which the runtime never counts or frees.
-/
def State.Persistent (state : State) (value : Value) : Prop :=
  ∀ address, value = .heap address →
    ∃ object, state.heap address = some object ∧ object.header.references = .uncounted

/-- One iteration of the loop of `lean_mark_persistent` keeps every persistent value persistent. -/
theorem MarkPersistentStep.preserves_persistent {worklist worklist' : List Value}
    {state state' : State}
    (step : MarkPersistentStep worklist state worklist' state') {value : Value}
    (persistent : state.Persistent value) :
    state'.Persistent value := by
  cases step with
  | tagged => exact persistent
  | persistent => exact persistent
  | @mark marked _ _ _ object _ _ _ =>
      intro address equal
      obtain ⟨found, lookup, uncounted⟩ := persistent address equal
      by_cases same : address = marked
      · subst same
        exact ⟨object.withReferences .uncounted, Heap.insert_self _ _ _, rfl⟩
      · exact ⟨found, (Heap.insert_other _ _ _ _ same).trans lookup, uncounted⟩

/-- A run of the loop of `lean_mark_persistent` keeps every persistent value persistent. -/
theorem MarkPersistentRun.preserves_persistent {worklist worklist' : List Value}
    {state state' : State}
    (run : MarkPersistentRun worklist state worklist' state') {value : Value}
    (persistent : state.Persistent value) :
    state'.Persistent value := by
  induction run with
  | refl => exact persistent
  | tail step _ ih => exact ih (step.preserves_persistent persistent)

/-- After `lean_mark_persistent(value)`, `value` is persistent. -/
theorem MarkPersistent.persistent {value : Value} {state state' : State}
    (mark : MarkPersistent value state state') :
    state'.Persistent value := by
  cases mark with
  | tail step rest =>
      cases step with
      | tagged =>
          apply rest.preserves_persistent
          intro address equal
          cases equal
      | persistent lookup uncounted =>
          apply rest.preserves_persistent
          intro address equal
          cases equal
          exact ⟨_, lookup, uncounted⟩
      | @mark marked _ _ _ object _ _ _ =>
          apply rest.preserves_persistent
          intro address equal
          cases equal
          exact ⟨object.withReferences .uncounted, Heap.insert_self _ _ _, rfl⟩

/--
`ClosedConstantRead init cell state cell' state' result` is the value of the reference
`lean_obj_once(&name, &name_once, name_init)` that `emitLeanFunReference` of Lean 4.37 prints for
an extracted closed term `name`, from `lean_obj_once` in `lean.h` and the machine code of
`lean_obj_once_cold` in `object.cpp.o` of `lib/lean/libleanrt.a`. `cell` is the stored value
once the once-token's state is 1, and `none` before. The first read runs the initializer
(`init`), stores its result, marks it persistent (`MarkPersistent`) and returns it; a later
read returns the stored value and changes nothing.
-/
inductive ClosedConstantRead (init : State → State → Value → Prop) :
    Option Value → State → Option Value → State → Value → Prop where
  | stored (value : Value) (state : State) :
      ClosedConstantRead init (some value) state (some value) state value
  | initial {state initialized marked : State} {value : Value}
      (run : init state initialized value)
      (mark : MarkPersistent value initialized marked) :
      ClosedConstantRead init none state (some value) marked value

/--
A read of a closed constant whose stored value is persistent returns a persistent value and
stores it: the first read marks the initializer's result, and a later read returns the stored
value.
-/
theorem ClosedConstantRead.persistent {init : State → State → Value → Prop}
    {cell cell' : Option Value} {state state' : State} {result : Value}
    (read : ClosedConstantRead init cell state cell' state' result)
    (stored : ∀ value, cell = some value → state.Persistent value) :
    cell' = some result ∧ state'.Persistent result := by
  cases read with
  | stored => exact ⟨rfl, stored _ rfl⟩
  | initial _ mark => exact ⟨rfl, mark.persistent⟩

end CertiLean.Runtime

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF

/--
Concrete literal refinement turns an `EvalLet.literal` step into
the exact modeled runtime evaluation.
-/
theorem concreteLiteralEvaluation
    {primitives : Runtime.Primitives}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {sourceState evaluatedState : Runtime.State}
    {resultType : Lean.Expr}
    {literal : LitValue}
    {sourceValue : Runtime.Value}
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState resultType
        (.lit literal) evaluatedState sourceValue) :
    Runtime.LiteralEvaluation RuntimeLimits.lean64 literal sourceState
      evaluatedState sourceValue := by
  exact
    literalRefinement literal sourceState evaluatedState sourceValue
      (EvalLet.literal_inv (rt := Runtime.model primitives) valueStep)

/-- Source result for a natural that fits the immediate range. -/
theorem naturalImmediateSourceResult
    {primitives : Runtime.Primitives}
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {sourceState evaluatedState : Runtime.State}
    {resultType : Lean.Expr}
    {value : Nat}
    {sourceValue : Runtime.Value}
    (small :
      value < Runtime.smallNatBound RuntimeLimits.lean64)
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState resultType
        (.lit (.nat value)) evaluatedState sourceValue) :
    evaluatedState = sourceState ∧ sourceValue = .tagged value := by
  have concrete :=
    concreteLiteralEvaluation literalRefinement valueStep
  cases concrete with
  | natImmediate =>
      exact ⟨rfl, rfl⟩
  | natMPZ large =>
      exact (Nat.not_lt_of_ge large small).elim

end CertiLean.EmitC.Simulation
