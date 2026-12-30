/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Base.Dropped
public meta import CertiLean.Base.PowerOfTwo
public meta import CertiLean.Contract.Certify.Arithmetic.Range
public meta import CertiLean.Contract.Rows.Claim
public meta import CertiLean.EndToEnd.Certify.CodeName
public meta import CertiLean.EndToEnd.Claim.ObjectCall
public meta import CertiLean.Simulation.Claim.TotalNat

public import CertiLean.Base.Dropped
public import CertiLean.Base.PowerOfTwo
public import CertiLean.Contract.Certify.Arithmetic.Range
public import CertiLean.Contract.Rows.Claim
public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.EndToEnd.Claim.ObjectCall
public import CertiLean.Simulation.Claim.TotalNat
public import CertiLean.EndToEnd.Certify.Payload

/-!
# Lean source → C correctness for the certified scalar bodies and module results

`certify` states `f.certified.total`, Lean source → C correctness (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`), next to `f.certified.refines` for a declaration `f` whose body it
certifies on the scalar route, when

* the Clight body of the function is call-free (`Clight.Statement.callFree`),
* the parameters of `f` (explicit or not) are of the types `Bool`, `UInt8`, `UInt16`, `UInt32`,
  `UInt64`, `USize`, `Char` (its code point `c.val`, a `uint32_t`), an enumeration (an inductive
  type without parameters, indices or fields, with 2 to 255 constructors) or a structure whose one
  field, not a proof, is again of such a type (`Int8` through the `UInt8` of its bits, `ISize`,
  `Std.IO.Process.PId`, `Inhabited Ordering`), in the rows of the impure parameters, and its result
  type is `Bool`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Char`, such an enumeration or
  such a structure, and
* the kernel checks the readback equation of the recorded body on each constructor of the
  `Bool` and enumeration parameters.

There is no `f.certified.total` for a `Nat` parameter: a total correctness claim over `Nat` states its values
through `Represent.nat` and `MemRep.nat`, the tagged values below `2^63`, and never over an `mpz`
object, which the heap boundary relates through its count word alone. A `Nat` result whose
readback is `.tagged n` has the statement of `Source.Claim.totalCorrect_of_refines_denote_nat`
with the output `MemRep.nat`, at every runtime interface and for a Clight body that may call the
header's `lean_unsigned_to_nat` (the run at the silent runtime `Runtime.Interface.silent` is the
only execution, `Source.Claim.totalCorrect_of_silentRuns`). For nested wrappers the proof
uses an injective projection to the natural payload. The theorem keeps the original
result type and checks the projection against the actual return word.
For a result type with a single value,
`Source.Claim.totalCorrect_of_refines_denote_single` uses the same execution argument with the
constant tag zero. It requires both the readback equation and a proof of uniqueness.

The theorem is `totalCorrect_of_refines_denote`: `Source.Claim.totalCorrect_of_callFree` applied to
`Source.Claim.returnsCorrectly_of_refines_denote`. The input `a` is the tuple of the arguments
(right-nested pairs, `Unit` without parameters), encoded as the scalars `scalarArgument` of its
components; the outcome is the Clight value `scalarValue (scalarResult b)` of the result `b`, which
is injective (`uint8Value_injective`, ..., `Source.Claim.boolValue_injective`,
`charValue_injective` for a `Char` by `Char.ext`,
`enumValue_injective` for an enumeration, with the left inverse `enumBack` of its bytes, and for a
structure with one field that of its field under `congrArg` of the constructor and structure eta).

`totalTheorem?` builds the statement and the proof; the kernel checks the call-free body (not
for a `Nat` or singleton result), the types of the encoded arguments, the scoping of the join
points and the readback equation (each by `Eq.refl`) when adding the theorem. When the kernel rejects
the readback equation by `Eq.refl` (a `USize` result, whose Lean value depends on the opaque
`System.Platform.numBits`, or a body the compiler simplified, such as `if c then x else x` to
`x`), `certify` states it again with the right side of each case rewritten by `simp` with the
representation and readback equations `readbackLemmas`, by type and width (`normalizedLeaf`).

Every statement comes with its scope (`TotalStatement`, `TotalScope`), which the report prints next
to the theorem: the runtime interfaces it is about (`TotalRuntime`: every runtime interface for
`totalTheorem?` and the call route; for the module route `moduleTotalTheorem?`,
`GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` from the refinement of the
module there (`Tactic.Certify.moduleGeneratedTotal?`; for a result read from the final memory,
every `base` with `GeneratedRuntime.ExcludesOn base`), or else `EndToEnd.dispatcher` only) and
the representations of the arguments and of the result
(`TotalRepresentation`: scalars, a tagged `Nat` below `2 ^ 63`, or a constructor read from the
final memory).

On the module route, a result of an `Option` or a product type whose fields are `Bool`, `UInt8`,
`UInt16`, `UInt32`, `Char`, `Nat` or again such types (`resultEncoding?`) is read from the final
memory (`moduleObjectTotalTheorem?`,
`Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars` over
`Source.Claim.clightMemorySystem`, or `Source.Claim.totalCorrect_of_generatedRuntime_image_scalars`
in every generated runtime): the readback equation is that the image
(`Source.Claim.Image.read?`) of the result of the declaration in its final state is the image of
`f a`, with constructor allocations and the boxings of small scalars answered by the closed
summaries of the module, and the C functions are closed under calls into `lean_alloc_ctor` and
`lean_ctor_set` (and `lean_box_uint32`, which boxes a `UInt32` or a `Char` field). A result
`none` is the tagged image of `lean_box(0)`, the boxed scalar `0` that the model of the source
gives a constructor with no runtime field (`ConstructorAllocation`).
A function on the callee route whose result type has one value (`singleValued?`), such as `Unit`
or a structure without fields, returns `lean_box(0)` in every runtime interface
(`Tactic.Certify.calleeNatTotalTheorem?`). A function on the callee route whose result is an
`Option` or a product with
an encoding of `resultEncoding?` (`WrapOf.wrap`) has the statement of the module route at that
encoding, in every generated runtime (`Tactic.Certify.calleeGeneratedTotal?`) or else over
`EndToEnd.dispatcher` only, with a constructor read from the final memory.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EndToEnd

/-- An injective natural-valued observation recovers the source result
from the tagged return word in every runtime. The readback equation
checks the actual body on all represented inputs. -/
theorem totalCorrect_of_refines_denote_indexed {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    (index : B → Nat) (inj : Function.Injective index) {f : A → B}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.tagged (index (f a))))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime (fun b => MemRep.nat.holds Memory.empty (index b))
        (fun _ _ v h k => inj (MemRep.nat.functional Memory.empty _ _ v h k))) f := by
  apply totalCorrect_of_silentRuns
  exact returnsCorrectly_of_refines_denote_nat (f := fun a => index (f a))
    refines holds typed hscoped readback runtime.silent

/-- A body returning the erased word represents the source result at every runtime when
the source type has just one value. The silent execution fixes the actual return word, while
uniqueness makes this constant representation distinguish all source results. -/
theorem totalCorrect_of_refines_denote_single {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    (unique : ∀ b b' : B, b = b') {f : A → B}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.tagged 0))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime (fun _ => MemRep.nat.holds Memory.empty 0)
        (fun b b' _ _ _ => unique b b')) f :=
  totalCorrect_of_refines_denote_indexed refines holds (fun _ => 0)
    (fun {_ _} _ => unique _ _) typed hscoped readback runtime

/-- **Lean source → C correctness from compiler IR → C refinement and a readback equation, for a call-free body.** A refinement
whose contract holds for `literalPrimitives`, a call-free Clight body, a body whose join points are
lexically scoped and the equation that the denotation of the body from the entry state of every
input `a` returns the scalar `res (f a)` give, in every runtime interface, that every execution of
`clightSystem` from a call on `(enc a).map scalarValue` with a call continuation, from every
memory, ends, and every outcome at which it ends is `scalarValue (res (f a))`. -/
theorem totalCorrect_of_refines_denote {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (hbody : function.body.callFree = true)
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.scalar (res (f a))))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_callFree (fun _ _ h => h) hbody
    (returnsCorrectly_of_refines_denote refines holds inj typed hscoped readback runtime)

set_option hygiene false in
/-- `value_injective name T word ctor inj doc` declares, with the docstring `doc`, the theorem
`name : ∀ b b' : T, ctor (word b) = ctor (word b') → b = b'`: the Clight value `ctor (word b)` of a
result `b : T` determines `b`, by the injectivity `inj : word a = word b ↔ a = b` of the conversion
`word` and that of the constructor `ctor`. One row below per unsigned result width whose Clight
value is a conversion of it (`UInt8` and `UInt16` into the `int` word, `USize` into the `long`
word). -/
local macro "value_injective " name:ident T:ident word:ident ctor:ident inj:ident doc:str :
    command => do
  let doc := mkMarkdownDocCommentFrom doc doc.getString
  `($doc:docComment
    theorem $name : ∀ b b' : $T, $ctor ($word b) = $ctor ($word b') → b = b' :=
      fun _ _ h => Iff.mp $inj (by injection h))

value_injective uint8Value_injective UInt8 UInt8.toUInt32 Concrete.Value.int UInt8.toUInt32_inj
  "`UInt8` results as the zero-extended `int` word `b.toUInt32`."
value_injective uint16Value_injective UInt16 UInt16.toUInt32 Concrete.Value.int UInt16.toUInt32_inj
  "`UInt16` results as the zero-extended `int` word `b.toUInt32`."
value_injective usizeValue_injective USize USize.toUInt64 Concrete.Value.long USize.toUInt64_inj
  "`USize` results as the `long` word `b.toUInt64`."

/-! The statements of the three rows, which `LeanScalar.injective` names by `mkConst`. -/

example : ∀ b b' : UInt8, Concrete.Value.int b.toUInt32 = .int b'.toUInt32 → b = b' :=
  uint8Value_injective

example : ∀ b b' : UInt16, Concrete.Value.int b.toUInt32 = .int b'.toUInt32 → b = b' :=
  uint16Value_injective

example : ∀ b b' : USize, Concrete.Value.long b.toUInt64 = .long b'.toUInt64 → b = b' :=
  usizeValue_injective

/-- A decision's byte determines its value because all decisions for the
same proposition agree. No proof is reconstructed from the byte. -/
theorem decisionValue_injective (p : Prop) :
    ∀ d d' : Decidable p, Concrete.Value.int (@decide p d).toUInt8.toUInt32 =
      .int (@decide p d').toUInt8.toUInt32 → d = d' :=
  fun _ _ _ => Subsingleton.elim _ _

/-- Enumeration results as the zero-extended byte of the index `index b`, for an index whose bytes
have a left inverse `back`. -/
theorem enumValue_injective {T : Type} (index : T → Nat) (back : UInt8 → T)
    (left : ∀ a, back (index a).toUInt8 = a) :
    ∀ b b' : T, Concrete.Value.int (index b).toUInt8.toUInt32 =
      .int (index b').toUInt8.toUInt32 → b = b' :=
  fun b b' h => (left b).symm.trans ((congrArg back (uint8Value_injective _ _ h)).trans (left b'))

/-- `Char` results as the `int` word of the code point `c.val`. -/
theorem charValue_injective :
    ∀ c c' : Char, Concrete.Value.int c.val = .int c'.val → c = c' :=
  fun _ _ h => Char.ext (by injection h)

/-! The `long` word of a `USize` sum, difference or product of values below `2 ^ 32` (on both
platforms of `System.Platform.numBits`), for the readback equations of `USize` results
(`Tactic.Certify.readbackLemmas`). -/

/-- The explicit conversion and numeral syntax compile to the same word.
The bound makes the result independent of the platform word size. -/
theorem usize_toUInt64_ofNat {n : Nat} (h : n < 4294967296) :
    (USize.ofNat n).toUInt64 = UInt64.ofNat n :=
  USize.toUInt64_ofNat h

/-- The `long` word of a `USize` sum below `2 ^ 32` is the sum of the words. -/
theorem usize_toUInt64_add_of_lt {a b : USize}
    (h : a.toUInt64.toNat + b.toUInt64.toNat < 4294967296) :
    (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := by
  apply UInt64.toNat_inj.1
  simp only [USize.toNat_toUInt64, USize.toNat_add, UInt64.toNat_add] at h ⊢
  have hs := USize.le_size
  rw [USize.size_eq_two_pow] at hs
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The `long` word of a `USize` product below `2 ^ 32` is the product of the words. -/
theorem usize_toUInt64_mul_of_lt {a b : USize}
    (h : a.toUInt64.toNat * b.toUInt64.toNat < 4294967296) :
    (a * b).toUInt64 = a.toUInt64 * b.toUInt64 := by
  apply UInt64.toNat_inj.1
  simp only [USize.toNat_toUInt64, USize.toNat_mul, UInt64.toNat_mul] at h ⊢
  have hs := USize.le_size
  rw [USize.size_eq_two_pow] at hs
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The `long` word of a `USize` difference without borrow is the difference of the words. -/
theorem usize_toUInt64_sub_of_le {a b : USize}
    (h : b.toUInt64.toNat ≤ a.toUInt64.toNat) :
    (a - b).toUInt64 = a.toUInt64 - b.toUInt64 := by
  apply UInt64.toNat_inj.1
  simp only [USize.toNat_toUInt64] at h
  rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 h),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using h))]
  simp

/-- Whether the body of every declaration of `P` with a body has lexically scoped join points
(`Guard.scopedOk` from no join point). -/
def bodiesScopedCheck (P : List (Decl .impure)) : Bool :=
  P.all fun declaration => match declaration.value with
    | .code body => Guard.scopedOk [] body
    | .extern _ => true

/-- A passing `bodiesScopedCheck P` gives the `joinsScoped` premise of
`totalCorrect_of_closedBody`: every body of a declaration of `P` has lexically scoped join
points. -/
theorem joinsScoped_of_bodiesScopedCheck {P : List (Decl .impure)}
    (checked : bodiesScopedCheck P = true) :
    ∀ declaration ∈ P, ∀ body, declaration.value = .code body →
      Guard.scopedOk [] body = true := by
  intro declaration member body value
  have scopedBody := List.all_eq_true.mp checked declaration member
  rw [value] at scopedBody
  exact scopedBody

/-- Scalar arguments of the types of the parameters of the declaration of a C definition whose
entry check passes (`Closing.Input.entryCheck`) have Clight values that the casts to the
parameter types of its Clight function fix, in every program, runtime interface and memory
(`argumentsCasted_of_ready`). -/
theorem argumentsCasted_of_entryCheck (input : Closing.Input)
    (checked : input.entryCheck = true) {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {memory : Memory.State}
    {arguments : List CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type)) :
    Concrete.Runtime.ArgumentsCasted program runtime memory
      (input.function.parameters.map Prod.snd)
      (arguments.map scalarValue) := by
  obtain ⟨_, _, _, ready, _⟩ := input.of_entryCheck checked
  exact argumentsCasted_of_ready ready typed

end CertiLean.Source.Claim

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.Source Source.Claim

/-- The run of a body of the module `P` that its readback equation gives: when the denotation of
`declaration` under the closed summaries of `P` answers the call on `arguments` from the empty
state with `result`, the body terminates with `result` from the bound arguments. -/
theorem exec_of_declDenote {P : List (Decl .impure)} {declaration : Decl .impure}
    {code : Code .impure} (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {arguments : List CertiLean.Runtime.Value} {n : Nat} {result : CertiLean.Runtime.Value}
    {finalState : CertiLean.Runtime.State}
    (answered :
      Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave declaration arguments
          CertiLean.Runtime.State.empty = some (finalState, result)) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter .empty) = some entryState ∧
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) ∧
      Source.Model.leave .empty bodyState = finalState := by
  erw [Readback.declDenote_code
    (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (enter := Source.Model.enter) (leave := Source.Model.leave) _ declaration value] at answered
  obtain ⟨entryState, bound, hrun⟩ := Option.bind_eq_some_iff.1 answered
  obtain ⟨⟨r, bodyState⟩, hdenote, hpair⟩ := Option.map_eq_some_iff.1 hrun
  cases hpair
  refine ⟨entryState, bodyState, (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.Model.prims.closeCalls P).call _ _ _).trans bound, ?_, rfl⟩
  exact Readback.denote_sound
    (σ := Readback.closedSummaries P (closeCallsSummaries P) Source.Model.enter Source.Model.leave n)
    (c := (Source.Model.prims.closeCalls P).call)
    (fun _ _ _ _ h =>
      Source.Model.literal?_iff.1 (by erw [Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => closeCallsSummaries_sound joinsScoped n h)
    (Guard.scopedOk_sound [] code (joinsScoped declaration mem code value))
    (Readback.JoinsRealize.nil _ _ _) hdenote

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Certify

meta section

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The `Runtime.Scalar` constructor of a row. -/
def _root_.CertiLean.EndToEnd.ScalarRow.scalarConstructor : ScalarRow → Name
  | .uint8 => ``CertiLean.Runtime.Scalar.uint8
  | .uint16 => ``CertiLean.Runtime.Scalar.uint16
  | .uint32 => ``CertiLean.Runtime.Scalar.uint32
  | .uint64 => ``CertiLean.Runtime.Scalar.uint64
  | .usize => ``CertiLean.Runtime.Scalar.usize
  | .float => ``CertiLean.Runtime.Scalar.floatBits
  | .float32 => ``CertiLean.Runtime.Scalar.float32Bits

/-- The row of an unsigned integer kind. -/
def _root_.CertiLean.EndToEnd.ScalarRow.ofKind : Source.ScalarKind → ScalarRow
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize

/-- The unsigned integer kind of a row, `none` for a floating-point row. -/
def _root_.CertiLean.EndToEnd.ScalarRow.kind? : ScalarRow → Option Source.ScalarKind
  | .uint8 => some .uint8
  | .uint16 => some .uint16
  | .uint32 => some .uint32
  | .uint64 => some .uint64
  | .usize => some .usize
  | .float | .float32 => none

/-! ## The scope of `f.certified.total`

Each `f.certified.total` that `certify` adds is total correctness under a scope, which the report prints next
to the theorem (`TotalScope.text`, and the JSON field `level3Scope`, `TotalScope.toJson`): the
runtime interfaces the statement is about, and how it represents the arguments and the result at
Clight. -/

/-- The runtime interfaces over which a statement `f.certified.total` holds. -/
inductive TotalRuntime where
  /-- Every `Concrete.Runtime.Interface`: the statement quantifies over `runtime`. -/
  | every
  /-- The runtime interface `EndToEnd.dispatcher program` of the program only (the generated
  runtime `GeneratedRuntime` over the empty interface, at the identifiers `dispatcherIds`). -/
  | dispatcher
  /-- `GeneratedRuntime base program ids` for every `base` without a transition for a payload
  external function (`GeneratedRuntime.ExcludesOn base`), or for every `base` (the module route
  of a scalar result, whose Clight functions call no external function). -/
  | generatedRuntime
  /-- `IsScalarRuntimeLayer.extend base` for every `base` without a transition of
  `lean_is_scalar` (`Tactic.Certify.objectTotalTheorem?`). -/
  | isScalarExtension
  /-- Generated runtime over the empty base with the projection identifiers of the inline header. -/
  | headerDispatcher
  /-- A single result at each external call of the contract runtime with the
  extent interpretation of MPZ objects. -/
  | chosen
  /-- Every runtime implementing the supplied callback on its represented arguments. -/
  | callback
  /-- A direct callee implements its Lean function on the given encoding.
  The caller supplies the initialized slots with any once flags set. The allocator supports the
  requested closures. Reachable external calls must be functional. -/
  | callee (entry source : Name) (globals closures : Nat)
  /-- Every runtime interface, on callers preserving the program's initial blocks. -/
  | preserved
  /-- Selected contract outcomes for every table of MPZ digits, with the
  runtime header required for releasing a heap number. -/
  | chosenDigits
  deriving Repr

/-- How a statement `f.certified.total` represents an argument or the result of `f` at Clight. -/
inductive TotalRepresentation where
  /-- The Clight value `scalarValue` of the scalar of a `Bool`, an unsigned integer or an
  enumeration (`Tactic.Certify.LeanScalar.encode`). -/
  | scalar
  /-- A natural number below `2 ^ 63` as `lean_box(n)` (`Source.Claim.Represent.nat`,
  `Source.Claim.MemRep.nat`); no `mpz` object. -/
  | taggedNat
  /-- A pointer to a constructor block whose tag and fields the final memory of the call reads
  (`Source.Claim.MemRep.ctor`). -/
  | constructor
  /-- The one element of a type with one element as `lean_box(0)` (`Source.Claim.MemRep.nat` at
  `0`, `Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates`). -/
  | single
  /-- An `Option UInt32` argument as `lean_box(0)` for `none` or a pointer to a fresh constructor
  block with the field `lean_box(n)` for `some n` in the caller's memory
  (`Source.Claim.objectInputs`; on the input image of the arguments `Source.Claim.imageInputs`,
  built by `Concrete.Runtime.objectImage`). -/
  | optionObject
  /-- A tagged constant or an allocated constructor with the source discriminant. -/
  | discriminant
  /-- A tagged value or a recursively encoded constructor tree with a buildable layout. -/
  | retainedTree
  /-- An `Int` between `-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`) as its scalar object
  `lean_box((unsigned)i)`, the word `taggedWord (Source.Model.intPayload i)`
  (`Tactic.Certify.LeanScalar.smallInt`). -/
  | smallInt
  /-- A `Float` as a `double` whose bits `Float.ofBits` reads as it
  (`Tactic.Header.LeanFloat.FloatRep`): several bit patterns of a NaN represent one value. -/
  | float
  /-- A `Float32` as a `float` whose bits `Float32.ofBits` reads as it
  (`Tactic.Header.LeanFloat32.Float32Rep`): several bit patterns of a NaN represent one value. -/
  | float32
  /-- A tagged integer argument with one bit reserved for the result. -/
  | additiveInt
  /-- A nonnegative integer represented by the same object before and after Nat-to-Int. -/
  | nonnegativeInt
  /-- A tagged Nat within the nonnegative small Int range. -/
  | natToInt
  /-- A tagged natural subject to both the conversion bound and its source predicate. -/
  | restrictedNatToInt
  /-- A tagged word or a live MPZ object. -/
  | natural
  /-- A signed scalar payload or a live MPZ object. -/
  | integer
  /-- A live object whose count fits a tagged result, including UTF-8 lengths. -/
  | boxedCount
  /-- A live array with its element count in the LP64 size field. -/
  | wordCount
  /-- A representable scalar array paired with an in-bounds index. -/
  | indexedArray
  /-- A natural shift exponent satisfying the counter bound or zero-result rule. -/
  | shiftExponent
  /-- A word that can be retained. The call increments its count or preserves a scalar. -/
  | retainedWord
  /-- A live LP64 string object with its complete UTF-8 byte sequence. -/
  | stringObject
  /-- A live constructor with the selected natural fields, tagged or MPZ. -/
  | naturalField
  /-- A live constructor with the selected integer fields, tagged or MPZ. -/
  | integerField
  /-- An initialized constructor path with the selected scalar field at its LP64 offset. -/
  | scalarField
  /-- The entire syntax tree reached through a warm object slot. -/
  | cachedSyntax
  /-- The parser description reached through a warm object slot. -/
  | cachedParser
  /-- The compiled body returns the same result for all argument values. -/
  | ignored
  /-- A function parameter implemented by a closure under its application contract. -/
  | closure
  /-- An argument or result of a callback, in its specified representation. -/
  | callbackValue
  /-- The operand or result is interpreted by a named callee's contract. -/
  | calleeValue
  /-- An erased argument such as the world parameter of a source action. -/
  | calleeErased
  /-- A captured object word, interpreted by an injective environment encoding. -/
  | captured
  /-- A returned function, with the resolved entry and each fixed operand checked. -/
  | closureResult
  /-- An object decoded from the published graph of a cached getter. -/
  | cachedData
  /-- A signed integer in an extension of the initialized memory for a stored operand. -/
  | storedInteger
  /-- The source tag at the end of a path of object fields, possibly empty.
  A branch that reads a scalar also requires its bytes at the selected offset. -/
  | fieldSwitch
  /-- Paths sharing one live object, with all observed Boolean bytes initialized. -/
  | booleanFields
  /-- A covered constructor image with bounded immediates and all tested tags. -/
  | tagImage
  /-- A held object path with the observed tags and any boxed enumeration byte. -/
  | projectedTags
  /-- Observed tags and bytes under the entry layouts and field claims. -/
  | shapedTests
  /-- An object decoded from global data in the program's initial memory. -/
  | groundData
  /-- An owned constructor with the source tag and any selected field bytes.
  The reached state must permit the release of the root. -/
  | ownedSwitch
  /-- A live constructor with the selected natural and integer fields. -/
  | numericFields
  /-- A tag observed without changing the global data needed for the result. -/
  | staticTag
  /-- A checked constructor with the tested field and buildable child images.
  An unchecked retain requires its selected child to be allocated. -/
  | recordFields
  /-- The observed constructor tag, with a represented numerical slot when tested. -/
  | tagNumeric
  /-- A measured collection field and a separate numerical field. -/
  | measuredFields
  /-- A projected signed operand and a second integer from an initialized cell. -/
  | storedIntegerField
  /-- An object in the final heap read from a slot written by a direct assignment. -/
  | assignedData
  /-- The result is the contents of a distinct, named Lean global in the caller. -/
  | namedGlobal (target : Name)
  deriving BEq, Repr

/-- The scope of a statement `f.certified.total`: its runtime interfaces, and the representations of
the arguments of `f`, in order, and of its result. -/
structure TotalScope where
  /-- The runtime interfaces of the statement. -/
  runtime : TotalRuntime
  /-- The representation of each argument, in order. -/
  inputs : List TotalRepresentation
  /-- The representation of the result. -/
  output : TotalRepresentation

/-- The runtime interfaces as the report prints them. -/
def TotalRuntime.text : TotalRuntime → String
  | .every => "every runtime interface"
  | .preserved => "every runtime, on memories preserving the initial program blocks"
  | .chosen => "generated runtime with selected MPZ contract outcomes"
  | .chosenDigits => "selected MPZ contract outcomes for every digit table, with malloc headers"
  | .callback => "runtime satisfying the callback contract for lean_apply_n"
  | .callee entry source globals closures =>
    let name := if entry == source then s!"{entry}" else s!"{entry} for {source}"
    let slots := if globals == 0 then "" else
      s!", with {globals} initialized global {if globals == 1 then "slot" else "slots"} \
        (once flags set where used)"
    let alloc := if closures == 0 then "" else
      s!", and the allocator supplies {closures} fresh {if closures == 1 then "closure" else "closures"}"
    s!"runtimes where {name} meets its contract on represented arguments and reachable external \
      calls are functional{slots}{alloc}"
  | .dispatcher => "EndToEnd.dispatcher"
  | .generatedRuntime => "GeneratedRuntime"
  | .headerDispatcher => "GeneratedRuntime over the empty base with inline header identifiers"
  | .isScalarExtension => "IsScalarRuntimeLayer.extend without lean_is_scalar"

/-- A representation as the report prints it. -/
def TotalRepresentation.text : TotalRepresentation → String
  | .ignored => "any value (unused)"
  | .ownedSwitch => "owned constructor with its source tag, any selected scalar field and release permissions"
  | .groundData => "object decoded from the initial program's global data"
  | .closure => "closure implementing the source function"
  | .callbackValue => "value in the callback representation"
  | .calleeValue => "value in the callee's representation"
  | .calleeErased => "source argument in the callee contract, erased in C"
  | .captured => "object word in the captured environment"
  | .closureResult => "closure with checked entry and fixed arguments. Invocation needs the entry contract"
  | .scalar => "scalar"
  | .taggedNat => "tagged Nat < 2^63"
  | .natural => "Nat (tagged or MPZ)"
  | .integer => "Int (tagged or MPZ)"
  | .storedIntegerField => "live constructor path to Int (tagged or MPZ), \
      with the constant operand initialized"
  | .storedInteger => "Int (tagged or MPZ) with the constant operand initialized"
  | .shiftExponent => "Nat exponent below 2^32 or with a zero shift result"
  | .boxedCount => "represented object or field with count below 2^63"
  | .indexedArray => "live scalar array within its LP64 capacity limit, index in bounds"
  | .wordCount => "live object with a stored count below 2^64, LP64"
  | .additiveInt => "tagged Int in [-2^30, 2^30)"
  | .natToInt => "tagged Nat < 2^31"
  | .restrictedNatToInt => "tagged Nat < 2^31 satisfying the source precondition"
  | .nonnegativeInt => "tagged Int in [0, 2^31)"
  | .constructor => "constructor read from the final memory"
  | .single => "lean_box(0) of a type with one value"
  | .optionObject => "Option UInt32 object"
  | .retainedWord => "retained object word with the same payload"
  | .stringObject => "live UTF-8 string object, byte size + 33 < 2^64"
  | .naturalField => "live constructor with selected retainable Nat fields (tagged or MPZ)"
  | .integerField => "live constructor with selected retainable Int fields (tagged or MPZ)"
  | .staticTag => "constructor tag read at a live pointer or bounded immediate, in memory \
      preserving the initial program blocks"
  | .measuredFields => "live constructor with LP64 collection bounds, count below 2^63, \
      and a retainable Nat field (tagged or MPZ)"
  | .numericFields => "live constructor with selected Nat and Int fields (tagged or MPZ)"
  | .scalarField => "live object with the scalar field initialized and ownership for any release"
  | .cachedSyntax => "Lean.Syntax in final memory after graph placement and once publication \
      from initial globals (cold initialization separate)"
  | .namedGlobal target => s!"word read from {target}. The global must hold its Lean value \
      before the call. Initialization is separate"
  | .assignedData => "decoded object in final memory with the replayed graph at its assigned \
      global (cold initialization separate)"
  | .cachedData => "decoded object in final memory after graph placement and once publication \
      from initial globals (cold initialization separate)"
  | .cachedParser => "Lean.ParserDescr in final memory after graph placement and once publication \
      from initial globals (cold initialization separate)"
  | .retainedTree => "buildable encoded object tree"
  | .discriminant => "constructor discriminant (tagged or heap object)"
  | .smallInt => "small Int scalar object"
  | .float => "double whose bits read as the Float"
  | .float32 => "float whose bits read as the Float32"
  | .fieldSwitch => "constructor tag at the root or a field path, with any selected scalar initialized"
  | .booleanFields => "one live object with all selected Boolean fields initialized at their paths"
  | .tagImage => "constructor image with the tested tags, bounded immediates and unshared owned roots"
  | .projectedTags => "live object path with the observed tags and any selected boxed byte"
  | .tagNumeric => "observed constructor tag and each selected numeric field (tagged or MPZ)"
  | .recordFields => "constructor layout with the tested scalar initialized and buildable child \
      images, including an allocated child for each unchecked retain"
  | .shapedTests => "observed tags and bytes under the checked constructor layouts and field claims"

/-- The scope as the plain report prints it after `f.certified.total`:
`Lean source → C: <runtime>; <arguments> -> <result>`, with `no argument` for a function without
arguments. -/
def TotalScope.text (scope : TotalScope) : String :=
  let inputs := if scope.inputs.isEmpty then "no argument" else
    ", ".intercalate (scope.inputs.map TotalRepresentation.text)
  s!"Lean source → C: {scope.runtime.text}; {inputs} -> {scope.output.text}"

/-- The scope as the JSON report prints it in the field `level3Scope`: the object with the fields
`runtime`, `inputs` (one per argument) and `output`, each as `text` prints it. -/
def TotalScope.toJson (scope : TotalScope) : Json :=
  Json.mkObj [("runtime", scope.runtime.text),
    ("inputs", Json.arr (scope.inputs.toArray.map fun r => Json.str r.text)),
    ("output", scope.output.text)]

/-- A statement `f.certified.total`, its proof, which the kernel checks when `certify` adds the
theorem, and its scope. -/
structure TotalStatement where
  /-- The statement. -/
  type : Expr
  /-- The proof. -/
  value : Expr
  /-- The scope of the statement. -/
  scope : TotalScope

/-- The Lean types `f.certified.total` encodes as a `Runtime.Scalar`: a row of an unsigned integer
type, `Bool` (the byte `b.toUInt8`), `Char` (the `UInt32` code point `c.val`), an enumeration
(the byte of its constructor index) and a structure whose one field is such a type (the scalar of
the field). `Float` and `Float32` are not such types: a NaN has more than one scalar, so the scalar
is no function of the value. -/
inductive LeanScalar where
  /-- `UInt8`, `UInt16`, `UInt32`, `UInt64` (the value) or `USize` (its `toUInt64`). -/
  | row (kind : Source.ScalarKind)
  /-- `Bool`, as the byte `b.toUInt8`. -/
  | bool
  /-- `Char`, as the `UInt32` word of its code point `c.val`, the type `uint32_t` of the C
  function. -/
  | char
  /-- The enumeration `type` with the constructors `constructors`, as the byte of the index
  `type.ctorIdx`. -/
  | enum (type : Name) (constructors : List Name)
  /-- A structure with one runtime field of type `inner.leanType`. The projection
  selects that field. The constructor still takes the erased proofs, so a caller
  that only has the C word cannot in general reconstruct the structure. -/
  | wrap (type constructor projection : Expr) (inner : LeanScalar)

  /-- A decision parameter is represented by its Boolean tag. The input still
  carries the original evidence, which cannot be reconstructed from a byte. -/
  | decision (proposition : Expr)

namespace LeanScalar

/-- Build a subtype scalar from the projection that computes its tagged payload.
The subtype value and proof stay available for the source application and header bounds. -/
private def taggedSubtype (base predicate : Name) (payload : Expr → Expr) : LeanScalar :=
  let t := mkConst base
  let p := mkConst predicate
  let type := mkApp2 (mkConst ``Subtype [1]) t p
  let val := mkApp3 (mkConst ``Subtype.val [1]) t p (.bvar 0)
  let tag := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (payload val)
  .wrap type (mkApp2 (mkConst ``Subtype.mk [1]) t p) (.lam `x type tag .default) (.row .uint64)

/-- Match a bounded scalar by its subtype predicate. -/
private def hasBound (predicate : Name) : LeanScalar → Bool
  | .wrap type .. => type.isAppOfArity ``Subtype 2 && type.appArg!.isConstOf predicate
  | _ => false

/-- The argument representation reserves one bit for the additive result. -/
@[no_expose] def additiveInt := taggedSubtype ``Int ``additiveOperand (mkApp (mkConst ``Source.Model.intPayload))

/-- Recover the signed value for an arithmetic row. -/
def additiveValue (x : Expr) :=
  mkApp3 (mkConst ``Subtype.val [1]) (mkConst ``Int) (mkConst ``additiveOperand) x

/-- Detect an argument of a bounded addition, subtraction or negation. -/
@[no_expose] def isAdditive := hasBound ``additiveOperand

/-- Reuse the same range proofs for the source projection and the Clight header.
The application is accepted only if its type is the actual bound being proved. -/
def additiveBound? (goal : Expr) (parts : Array Expr) : MetaM (Option Expr) := do
  unless goal.isAppOfArity ``Source.Model.IntSmall 1 &&
      (parts.size == 1 || parts.size == 2) &&
      parts.all (fun x => x.isAppOfArity ``Subtype.val 3 &&
        x.appFn!.appArg!.isConstOf ``additiveOperand) do return none
  let values := parts.map Expr.appArg!
  for x in values do
    let h := mkApp (mkConst ``operandSmall) x
    if ← isDefEq goal (← inferType h) then return some h
  let lemmas := if values.size == 1 then [``negSmall] else [``addSmall, ``subSmall]
  for lemma in lemmas do
    let h := mkAppN (mkConst lemma) values
    if ← isDefEq goal (← inferType h) then return some h
  return none

/-- The natural payload carried by a conversion input. -/
def signedNatValue (x : Expr) :=
  mkApp3 (mkConst ``Subtype.val [1]) (mkConst ``Nat) (mkConst ``fitsSigned) x

/-- The conversion argument keeps the tagged natural representation. -/
@[no_expose] def signedNat := taggedSubtype ``Nat ``fitsSigned id

/-- A dependent proof adds a subtype around the bounded natural. -/
@[no_expose] def isRestrictedNat : LeanScalar → Bool
  | .wrap _ _ _ inner => hasBound ``fitsSigned inner
  | _ => false

/-- Both input types pass the same tagged natural to the header. -/
@[no_expose] def isSignedNat (s : LeanScalar) : Bool :=
  hasBound ``fitsSigned s || s.isRestrictedNat

/-- Recover the bounded natural inside a proof-carrying argument. -/
def signedInput (s : LeanScalar) (x : Expr) : Expr :=
  match s with
  | .wrap _ _ projection _ => if s.isRestrictedNat then mkApp projection x else x
  | _ => x

/-- Encode the result as the tagged word returned by the conversion row. -/
@[no_expose] def nonnegativeInt := taggedSubtype ``Int ``nonnegativeSmall (mkApp (mkConst ``Int.toNat))

/-- The type `{i : Int // Source.Model.IntSmall i}` of the Lean value of a `smallInt`. -/
def smallIntType : Expr :=
  mkApp2 (mkConst ``Subtype [1]) (mkConst ``Int) (mkConst ``Source.Model.IntSmall)

/-- The `Int` `x.val` of the Lean value `x : {i : Int // IntSmall i}` of a `smallInt`. -/
def smallIntValue (x : Expr) : Expr :=
  mkApp3 (mkConst ``Subtype.val [1]) (mkConst ``Int) (mkConst ``Source.Model.IntSmall) x

/-- The proof `x.property : IntSmall x.val` of the proposition `goal` when it is
`Source.Model.IntSmall (smallIntValue x)`, the bound of the Lean value `x` of a `smallInt`. -/
def smallIntBound? (goal : Expr) : Option Expr :=
  if goal.isAppOfArity ``Source.Model.IntSmall 1 &&
      goal.appArg!.isAppOfArity ``Subtype.val 3 then
    some (mkApp3 (mkConst ``Subtype.property [1]) (mkConst ``Int)
      (mkConst ``Source.Model.IntSmall) goal.appArg!.appArg!)
  else none

/-- The scalar of an `Int` parameter between `-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`)
of a callee of the call route: the structure `{i : Int // IntSmall i}` (`smallIntType`) as the
`UInt64` word `taggedWord (Source.Model.intPayload x.val)` of its scalar object
`lean_box((unsigned)i)`, the Clight value `Value.long (taggedWord (intPayload i))` that
`Calls.taggedInt?` reads. It is a `wrap` whose projection is
`fun x => taggedWord (intPayload x.val)`, so `encode`, `leanType`, `impureRow` and the casted
argument of `wrap` (`Calls.castedLemma`) are those of the word; its constructor field is the
structure's own `Subtype.mk` (on the `Int` and its bound, not on the word): the readers of a
parameter (`Calls.argumentOf`, the bridge's decoder) test `isSmallInt` before `wrap`, and
`injective` handles bounded arithmetic results by `smallIntTag_injective`. The
parameter signature gives it to an `Int` parameter whose impure parameter is an object
(`parameterSignatureOf?`). -/
def smallInt : LeanScalar :=
  .wrap smallIntType
    (mkApp2 (mkConst ``Subtype.mk [1]) (mkConst ``Int) (mkConst ``Source.Model.IntSmall))
    (.lam `x smallIntType (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord)
      (mkApp (mkConst ``Source.Model.intPayload) (smallIntValue (.bvar 0)))) .default)
    (.row .uint64)

/-- Whether a `LeanScalar` is `smallInt` (a `wrap` of `smallIntType`). -/
def isSmallInt : LeanScalar → Bool
  | .wrap type .. => type == smallIntType
  | _ => false

/-- The proposition `n < 2 ^ 63` (at the literal `9223372036854775808`) of a `Nat` `n`: the
bound below which the scalar object `lean_box(n)` of `n` is the tagged word
`Concrete.Runtime.taggedWord n` (`LEAN_MAX_SMALL_NAT`, lean.h:1688, on a 64-bit target). -/
def smallNatBoundOf (n : Expr) : Expr :=
  mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) n (mkNatLit (2 ^ 63))

/-- The predicate `fun n => n < 2 ^ 63` (`smallNatBoundOf`) of the Lean value of a `smallNat`. -/
def smallNatPredicate : Expr :=
  .lam `n (mkConst ``Nat) (smallNatBoundOf (.bvar 0)) .default

/-- The type `{n : Nat // n < 2 ^ 63}` of the Lean value of a `smallNat`. -/
def smallNatType : Expr :=
  mkApp2 (mkConst ``Subtype [1]) (mkConst ``Nat) smallNatPredicate

/-- The `Nat` `x.val` of the Lean value `x : {n : Nat // n < 2 ^ 63}` of a `smallNat`. -/
def smallNatValue (x : Expr) : Expr :=
  mkApp3 (mkConst ``Subtype.val [1]) (mkConst ``Nat) smallNatPredicate x

/-- The scalar of a `Nat` parameter below `2 ^ 63` of a callee of the call route: the structure
`{n : Nat // n < 2 ^ 63}` (`smallNatType`) as the `UInt64` word `taggedWord x.val` of its scalar
object `lean_box(n)`, the Clight value `Value.long (taggedWord n)` that `Calls.taggedNat?` reads.
As `smallInt`, it is a `wrap` whose projection is `fun x => taggedWord x.val`, and its constructor
field is the structure's own `Subtype.mk`. Only the call route asks for it
(`parameterSignatureWith?` at `taggedNat := true`, through `scalarSignatureWith?`;
`parameterSignatureOf?` passes `false`). -/
def smallNat : LeanScalar :=
  .wrap smallNatType
    (mkApp2 (mkConst ``Subtype.mk [1]) (mkConst ``Nat) smallNatPredicate)
    (.lam `x smallNatType (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord)
      (smallNatValue (.bvar 0))) .default)
    (.row .uint64)

/-- Whether a `LeanScalar` is `smallNat` (a `wrap` of `smallNatType`). -/
def isSmallNat : LeanScalar → Bool
  | .wrap type .. => type == smallNatType
  | _ => false

/-- Whether a `LeanScalar` is the scalar object of a tagged value, whose impure parameter is an
object, including narrower arithmetic domains. -/
def isTagged (scalar : LeanScalar) : Bool :=
  scalar.isSmallInt || scalar.isSmallNat || scalar.isSignedNat || scalar.isAdditive

/-- The scalar of a `Nat` result of a callee of the call route: the `Nat` `n` as the `UInt64` word
`taggedWord n` of its scalar object `lean_box(n)`, the Clight value `scalarValue (.uint64
(taggedWord n))`, which is `Value.long (taggedWord n)` by definition (a form that `Calls.taggedNat?`
reads). It is a `wrap` of `Nat` whose projection is `taggedWord`. No parameter has it (`ofType?`
gives it to no type), so its constructor field `UInt64.toNat` is never read; only the callees of
the call route that are not its root have it (`scalarSignatureWith?` at `taggedResult`), so the
injectivity of the root's result (`injective`) never reads it either. The `Computes` theorem of
such a callee is a theorem for every value of its result, and a caller that compares the result
with a header row asks the bound of the row (`n < 2 ^ 63`) of the `Nat` it reads. -/
def taggedNatResult : LeanScalar :=
  .wrap (mkConst ``Nat) (mkConst ``UInt64.toNat)
    (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (.row .uint64)

/-- The proof `x.property : x.val < 2 ^ 63` of the proposition `goal` when it is `x.val < b` for
the Lean value `x` of a `smallNat` (`smallNatValue`) and a `b` that is `2 ^ 63` up to
definitional unfolding (such as the literal or `2 ^ 63`), the bound of a header row's `Nat`
argument at a parameter of a callee. -/
def smallNatBound? (goal : Expr) : MetaM (Option Expr) := do
  unless goal.isAppOfArity ``LT.lt 4 && (goal.getArg! 0).isConstOf ``Nat do return none
  let value := goal.getArg! 2
  if value.isAppOfArity ``Subtype.val 3 && value.appFn!.appArg!.isConstOf ``fitsSigned &&
      (← isDefEq (goal.getArg! 3) (mkNatLit (2 ^ 31))) then
    return some (mkApp3 (mkConst ``Subtype.property [1]) (mkConst ``Nat) (mkConst ``fitsSigned)
      value.appArg!)
  unless value.isAppOfArity ``Subtype.val 3 && value.appFn!.appArg! == smallNatPredicate do
    return none
  unless ← isDefEq (goal.getArg! 3) (mkNatLit (2 ^ 63)) do return none
  return some (mkApp3 (mkConst ``Subtype.property [1]) (mkConst ``Nat) smallNatPredicate
    value.appArg!)

/-- The `LeanScalar` of a Lean type, if it is one: `Bool`, `Char`, an unsigned integer type, an
enumeration (`byteEnumeration?`) or a structure whose one data field has a `LeanScalar` type
(`wrap?`). A transparent alias such as `Lean.Level.Data` uses the row of its definition. -/
partial def ofType? (type : Expr) : MetaM (Option LeanScalar) := do
  -- Normalize defined types only. An alias can hide the row of an argument, result or
  -- structure field. The signature still checks that row against the compiled parameter.
  let type := type.consumeMData
  let type ← match type.getAppFn.constName? with
    | some name => match (← getEnv).find? name with
      | some (.defnInfo _) => withTransparency .default (whnf type)
      | _ => pure type
    | none => pure type
  if let .const name [] := type then
    if name == ``Bool then return some .bool
    if name == ``Char then return some .char
    if let some kind := (ScalarRow.ofTypeName name).bind (·.kind?) then return some (.row kind)
    if let some constructors := byteEnumeration? (← getEnv) name then return some (.enum name constructors)
  wrap? type
where
  /-- Pick the unique field with runtime data. Proof fields, even ones depending on
  that field, disappear during lowering. Never project from a recursive structure. -/
  wrap? (type : Expr) : MetaM (Option LeanScalar) := do
    if type.hasFVar || type.hasMVar || type.hasLevelParam then return none
    let .const name levels := type.getAppFn | return none
    let env ← getEnv
    let some (.inductInfo info) := env.find? name | return none
    let parameters := type.getAppArgs
    unless info.numIndices == 0 && !info.isRec && info.numParams == parameters.size do
      return none
    let [constructorName] := info.ctors | return none
    let some constructorInfo := env.find? constructorName | return none
    let constructorType ← Meta.instantiateForall (constructorInfo.instantiateTypeLevelParams levels)
      parameters
    forallTelescope constructorType fun xs _ => do
      let mut data := none
      for x in xs, field in [:xs.size] do
        let fieldType ← inferType x
        if ← isProp fieldType then continue
        if data.isSome || fieldType.hasFVar then return none
        data := some (field, fieldType)
      let some (field, fieldType) := data | return none
      -- A module-local inductive copied into the certificate environment
      -- may have no elaborator metadata. Its kernel projections still work.
      let projection := match (getStructureInfo? env name).bind (·.getProjFn? field) with
        | some p => mkAppN (mkConst p levels) parameters
        | none => mkLambda `x .default type (mkProj name field (mkBVar 0))
      let some inner ← ofType? fieldType | return none
      return some (.wrap type (mkAppN (mkConst constructorName levels) parameters)
        projection inner)

/-- Keep the refinement theorem when a single-field wrapper or a transparent
alias hides a scalar. Expose arguments hidden by function aliases too, so the
call proof can add source correctness without replacing the refinement. -/
def wrapSignature (f : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.find? f | return false
  -- An alias of a primitive, with its own function type left intact,
  -- already uses the callee's representation. Keep its direct call proof.
  if !info.type.isForall then
    if let some (.const target _) := info.value? then
      if isExtern env target then return false
  forallTelescopeReducing info.type fun xs result => do
    for type in (← xs.mapM inferType).push result do
      let some scalar ← ofType? type | continue
      if let .wrap .. := scalar then return true
      if let some name := type.consumeMData.getAppFn.constName? then
        if let some (.defnInfo _) := env.find? name then return true
    return false

/-- The row of the impure LCNF parameter of a `LeanScalar`. -/
def impureRow : LeanScalar → ScalarRow
  | .row kind => .ofKind kind
  | .decision _ | .bool | .enum .. => .uint8
  | .char => .uint32
  | .wrap _ _ _ inner => inner.impureRow

/-- Whether the impure LCNF parameter type `type` is that of a `LeanScalar`: its row
(`impureRow`), or for a tagged scalar (`isTagged`: a `smallInt` or a `smallNat`) an object type
other than `lcErased` (`EmitC.Direct.isObjectType`). -/
def fitsImpure (scalar : LeanScalar) (type : Expr) : Bool :=
  if scalar.isTagged then EmitC.Direct.isObjectType type && !type.isConstOf ``lcErased
  else ScalarRow.ofImpureType? type == some scalar.impureRow

/-- The Lean value of the parameter `x` of a `LeanScalar` as the function takes it: the `Int`
`x.val` of a `smallInt` (`smallIntValue`), the `Nat` `x.val` of a `smallNat` (`smallNatValue`),
and `x` itself otherwise. -/
def value (x : Expr) (scalar : LeanScalar) : Expr :=
  if scalar.isSmallInt then smallIntValue x else if scalar.isSmallNat then smallNatValue x else x

/-- The `Runtime.Scalar` of the value `x` of a `LeanScalar`. -/
def encode (x : Expr) : LeanScalar → Expr
  | .row .usize => mkApp (mkConst ``CertiLean.Runtime.Scalar.usize) (mkApp (mkConst ``USize.toUInt64) x)
  | .row kind => mkApp (mkConst (ScalarRow.ofKind kind).scalarConstructor) x
  | .decision p => mkApp (mkConst ``CertiLean.Runtime.Scalar.uint8)
      (mkApp (mkConst ``Bool.toUInt8) (mkApp2 (mkConst ``Decidable.decide) p x))
  | .bool => mkApp (mkConst ``CertiLean.Runtime.Scalar.uint8) (mkApp (mkConst ``Bool.toUInt8) x)
  | .char => mkApp (mkConst ``CertiLean.Runtime.Scalar.uint32) (mkApp (mkConst ``Char.val) x)
  | .enum type _ => mkApp (mkConst ``CertiLean.Runtime.Scalar.uint8) (enumByte type x)
  | .wrap _ _ projection inner => inner.encode (mkApp projection x)

/-- The eliminator and constructors of a Boolean, enumeration or decision for readback. -/
def cases? : LeanScalar → Option (Name × List Expr)
  | .bool => some (``Bool.casesOn, [mkConst ``Bool.false, mkConst ``Bool.true])
  | .enum type constructors => some (Name.str type "casesOn", constructors.map mkConst)
  | .decision p => some (``Decidable.falseTrueCases,
      [mkApp (mkConst ``Decidable.isFalse) p, mkApp (mkConst ``Decidable.isTrue) p])
  | .row _ | .char | .wrap .. => none

/-- The Lean type of a `LeanScalar` value. -/
def leanType : LeanScalar → Expr
  | .row .uint8 => mkConst ``UInt8
  | .row .uint16 => mkConst ``UInt16
  | .row .uint32 => mkConst ``UInt32
  | .row .uint64 => mkConst ``UInt64
  | .row .usize => mkConst ``USize
  | .bool => mkConst ``Bool
  | .char => mkConst ``Char
  | .enum type _ => mkConst type
  | .wrap type .. => type
  | .decision p => mkApp (mkConst ``Decidable) p

end LeanScalar

/-- A proof of the equation `goal`, by `casesOn` on each of `splits` (variables of `Bool`, `Decidable p` or
enumeration type) and the proof `leaf` of the equation at each leaf. -/
partial def casesProve (leaf : Expr → MetaM Expr) (goal : Expr) :
    List (Expr × Name × List Expr) → MetaM Expr
  | [] => leaf goal
  | (x, casesOn, constructors) :: rest => do
    let motive ← withLocalDeclD `x (← inferType x) fun y =>
      mkLambdaFVars #[y] (goal.replaceFVar x y)
    -- Decision constructors carry proofs. Keep them local to each branch
    -- while checking the source equation under the corresponding Boolean tag.
    if casesOn == ``Decidable.falseTrueCases then
      let minors ← constructors.mapM fun constructor => do
        let .forallE _ proofType _ _ ← inferType constructor
          | throwError "expected a decision constructor"
        withLocalDeclD `h proofType fun h => do
          let proof ← casesProve leaf (goal.replaceFVar x (mkApp constructor h)) rest
          mkLambdaFVars #[h] proof
      return mkAppN (mkConst casesOn [0]) (#[(← inferType x).appArg!, motive] ++ minors.toArray ++ #[x])
    let minors ← constructors.mapM fun constructor =>
      casesProve leaf (goal.replaceFVar x constructor) rest
    return mkAppN (mkConst casesOn [Level.zero]) (#[motive, x] ++ minors.toArray)

/-- `Eq.refl` of the right side of the equation `goal`, checked by the kernel. -/
def reflLeaf (goal : Expr) : MetaM Expr := do
  let some (type, _, right) := goal.eq? | throwError "not an equation: {goal}"
  let .const _ [level] := goal.getAppFn | throwError "not an equation: {goal}"
  return mkApp2 (mkConst ``Eq.refl [level]) type right

/-- A proof of the equation `goal`, by `casesOn` on each of `splits` (variables of `Bool`, `Decidable p` or
enumeration type) and `Eq.refl` of the right side at each leaf. -/
def casesRefl (goal : Expr) (splits : List (Expr × Name × List Expr)) : MetaM Expr :=
  casesProve reflLeaf goal splits

/-- The representation and readback equations by which `normalizedLeaf` rewrites the right side
of a readback equation, by type and width and not per function: `ite_self`; for each of `UInt8`,
`UInt16`, `UInt32`, `UInt64` and `USize`, its identities `x ||| 0 = x`, `0 ||| x = x`,
`x &&& 0 = 0`, `0 &&& x = 0`, `x ^^^ 0 = x`, `0 ^^^ x = x`, `x ^^^ x = 0`, `x &&& x = x`,
`x ||| x = x`, `x + 0 = x`, `0 + x = x`, `x * 0 = 0`, `0 * x = 0`, `x - 0 = x`, `x - x = 0`,
`x * 1 = x`, `1 * x = x`, `¬ x < x`, `¬ x < 0` and `x ≤ x`, and the identities that Lean 4.37's
constant folder adds (`Lean.Compiler.LCNF.Simp.ConstantFold`): `0 / x = 0`, `x / 1 = x`,
`x % 0 = x`, `0 % x = 0`, `x % 1 = 0`, `x % x = 0`, `x <<< 0 = x`, `0 <<< x = 0`, `x >>> 0 = x`,
`0 >>> x = 0`, `-1 &&& x = x`, `x &&& -1 = x`, `-1 ||| x = -1` and `x ||| -1 = -1`, the last four
also at the all-ones numeral of `UInt8`, `UInt16`, `UInt32` and `UInt64` (`2 ^ bits - 1` of the
width table below: each entry is the core statement with `-1` replaced by the numeral, proved by
the core lemma, the kernel checking `-1` against the numeral; the constant folder folds
`65535 &&& x` to `x` by the `leftRightNeutral (-1)` rule of `land` and the
`leftRightAnnihilator (-1)` rule of `lor`, and a source that writes the numeral is not matched by
`UInt16.neg_one_and`, which states `-1`; `USize` has no numeral form, its all-ones word depends on
`System.Platform.numBits`); and the `long` word of a `USize` literal below `2 ^ 32`
(`USize.toUInt64_ofNat`), of `&&&`, `|||` and `^^^`
(`USize.toUInt64_and`, ...) and of sums, products and differences below `2 ^ 32`
(`Source.Claim.usize_toUInt64_add_of_lt`, ...), which do not depend on
`System.Platform.numBits`. -/
def readbackLemmas : MetaM SimpTheorems := do
  let env ← getEnv
  let mut names := #[``ite_self, ``USize.toUInt64_ofNat, ``USize.toUInt64_and,
    ``USize.toUInt64_or, ``USize.toUInt64_xor, ``Source.Claim.usize_toUInt64_ofNat,
    ``Source.Claim.usize_toUInt64_add_of_lt,
    ``Source.Claim.usize_toUInt64_mul_of_lt, ``Source.Claim.usize_toUInt64_sub_of_le]
  for type in [`UInt8, `UInt16, `UInt32, `UInt64, `USize] do
    for identity in [`or_zero, `zero_or, `and_zero, `zero_and, `xor_zero, `zero_xor, `xor_self,
        `and_self, `or_self, `add_zero, `zero_add, `mul_zero, `zero_mul, `sub_zero, `sub_self,
        `mul_one, `one_mul, `lt_irrefl, `not_lt_zero, `le_refl, `zero_div, `div_one, `mod_zero,
        `zero_mod, `mod_one, `mod_self, `shiftLeft_zero, `zero_shiftLeft, `shiftRight_zero,
        `zero_shiftRight, `neg_one_and, `and_neg_one, `neg_one_or, `or_neg_one] do
      if env.contains (type ++ identity) then names := names.push (type ++ identity)
  let mut theorems ← names.foldlM (init := {}) fun theorems name => theorems.addConst name
  for (type, bits) in [(`UInt8, 8), (`UInt16, 16), (`UInt32, 32), (`UInt64, 64)] do
    let allOnes ← mkNumeral (mkConst type) (2 ^ bits - 1)
    for identity in [`neg_one_and, `and_neg_one, `neg_one_or, `or_neg_one] do
      let name := type ++ identity
      if !env.contains name then continue
      let core := (← getConstInfo name).type
      let stated := core.replace fun e =>
        if e.isAppOfArity ``Neg.neg 3 && (e.getArg! 2).isAppOfArity ``OfNat.ofNat 3 &&
            (e.getArg! 2).getArg! 1 == mkRawNatLit 1 then some allOnes else none
      if stated == core then throwError "readbackLemmas: no `-1` in {name}"
      theorems ← theorems.add (.other (name ++ `allOnes)) #[]
        (← mkExpectedTypeHint (mkConst name) stated)
  return theorems

/-- The simprocs of the rewritings with `readbackLemmas`: the default ones, and the step that writes the
shifts of the compiler for products and quotients by a literal power of two
(`PowerOfTwo.shiftStep`). -/
def readbackSimprocs : MetaM Simp.SimprocsArray :=
  return #[PowerOfTwo.withShifts (← Meta.Simp.getSimprocs)]

/-- Whether `name` is unfolded by `normalizedLeaf`: a definition of the module `module` (`none`
for the current module), which is neither a matcher, an instance, a projection nor compiled by
structural or well-founded recursion. -/
def unfoldsInReadback (env : Environment) (module : Option ModuleIdx) (name : Name) : Bool :=
  env.getModuleIdxFor? name == module && !isMatcherCore env name && !isInstanceCore env name &&
    !env.isProjectionFn name &&
    match env.find? name with
    | some (.defnInfo info) => (info.value.find? fun e => match e with
        | .const c _ => c == ``WellFounded.fix || c.isStr && (c.getString! == "brecOn" ||
            c.getString! == "rec" || c.getString! == "binductionOn")
        | _ => false).isNone
    | _ => false

/-- A proof of the leaf equation `goal` of the readback of `f`: the right side, with the
definitions of the module of `f` unfolded (`unfoldsInReadback`, by `deltaExpand`, which the
kernel checks by `δ`), is rewritten by `simp` with `readbackLemmas` and `readbackSimprocs`
(`zeta`, `iota`, ground literal arithmetic, `if` on decided conditions, shifts for powers of two) to
`r`, and the left side is `r` by `Eq.refl` (checked by the kernel). Without a rewrite, `reflLeaf`. -/
def normalizedLeaf (f : Name) (goal : Expr) : MetaM Expr := do
  let some (type, left, right) := goal.eq? | throwError "not an equation: {goal}"
  let .const _ [level] := goal.getAppFn | throwError "not an equation: {goal}"
  let env ← getEnv
  let module := env.getModuleIdxFor? f
  let expanded ← deltaExpand right (unfoldsInReadback env module)
  let config : Meta.Simp.Config := { zeta := true, beta := true, iota := true, decide := false }
  let context ← Meta.Simp.mkContext config (simpTheorems := #[← readbackLemmas])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp expanded context (simprocs := ← readbackSimprocs)
  let some proof := result.proof? | reflLeaf goal
  -- `Eq.trans (Eq.refl r : left = r) (proof : right = r).symm`
  return mkApp6 (mkConst ``Eq.trans [level]) type left result.expr right
    (mkApp2 (mkConst ``Eq.refl [level]) type result.expr)
    (mkApp4 (mkConst ``Eq.symm [level]) type right result.expr proof)

/-- The left inverse of the bytes of the constructors `constructors` of the enumeration `type`:
`fun u => if u = enumByte c₀ then c₀ else if ... else cₙ` (the last constructor when no earlier
byte is `u`). -/
def enumBack (type : Name) (constructors : List Name) : MetaM Expr := do
  let some last := constructors.getLast? | throwError "{type} has no constructors"
  let byteType := mkConst ``UInt8
  withLocalDeclD `u byteType fun u => do
    let body := constructors.dropLast.foldr (init := mkConst last) fun c rest =>
      let byte := enumByte type (mkConst c)
      mkApp5 (mkConst ``ite [1]) (mkConst type) (mkApp3 (mkConst ``Eq [1]) byteType u byte)
        (mkApp2 (mkConst ``instDecidableEqUInt8) u byte) (mkConst c) rest
    mkLambdaFVars #[u] body

/-- The proof that the Clight value of the scalar of a result type is injective:
`Source.Claim.uint8Value_injective`, ..., `Source.Claim.boolValue_injective`, for an
enumeration `Source.Claim.enumValue_injective` with `enumBack` and its left inverse equation, by
`casesOn` and `Eq.refl` on each constructor, and for a structure with a scalar field
(`LeanScalar.wrap`) `fun b b' h => congrArg constructor (inner (projection b) (projection b') h)`
from the proof `inner` of its field, whose type `constructor (projection b) = constructor
(projection b')` is `b = b'` by structure eta. When the constructor also takes proofs, elimination
and proof irrelevance identify the structures instead. -/
def LeanScalar.injective : LeanScalar → MetaM Expr
  | .row .uint8 => return mkConst ``Source.Claim.uint8Value_injective
  | .row .uint16 => return mkConst ``Source.Claim.uint16Value_injective
  | .row .uint32 => return mkConst ``Source.Claim.uint32Value_injective
  | .row .uint64 => return mkConst ``Tactic.Header.longValue_injective
  | .row .usize => return mkConst ``Source.Claim.usizeValue_injective
  | .decision p => return mkApp (mkConst ``Source.Claim.decisionValue_injective) p
  | .bool => return mkConst ``Source.Claim.boolValue_injective
  | .char => return mkConst ``Source.Claim.charValue_injective
  | .enum type constructors => do
    let back ← enumBack type constructors
    let left ← withLocalDeclD `a (mkConst type) fun a => do
      let goal ← mkEq (mkApp back (enumByte type a)).headBeta a
      mkLambdaFVars #[a]
        (← casesRefl goal [(a, Name.str type "casesOn", constructors.map mkConst)])
    return mkApp4 (mkConst ``Source.Claim.enumValue_injective) (mkConst type)
      (mkConst (Name.str type "ctorIdx")) back left
  | .wrap type constructor projection inner => do
    if type == LeanScalar.smallIntType then return mkConst ``LeanScalar.smallIntTag_injective
    if type == LeanScalar.nonnegativeInt.leanType then return mkConst ``LeanScalar.nonnegativeTag_injective
    let innerE ← inner.injective
    let innerType := inner.leanType
    let (innerLevel, level) := (← getLevel innerType, ← getLevel type)
    -- A constructor with proof fields cannot be applied to the data field alone.
    -- Eliminate both records and identify the data fields. Proof irrelevance
    -- then gives equality, including when the proofs mention those fields.
    if (← getConstInfoCtor constructor.getAppFn.constName!).numFields > 1 then
      let goal ← withLocalDeclD `b type fun b => withLocalDeclD `c type fun c => do
        mkForallFVars #[b, c] (← mkArrow (← mkEq (mkApp projection b) (mkApp projection c))
          (← mkEq b c))
      let eq ← mkFreshExprMVar goal
      let (args, target) ← eq.mvarId!.introN 2
      for left in ← target.cases args[0]! do
        for right in ← left.mvarId.cases args[1]! do
          let (h, target) ← right.mvarId.intro1
          for branch in ← target.cases h do branch.mvarId.refl
      let eq ← instantiateMVars eq
      return ← withLocalDeclD `b type fun b => withLocalDeclD `c type fun c => do
        let innerProof := mkApp2 innerE (mkApp projection b) (mkApp projection c)
        let .forallE _ premise _ _ ← whnfR (← inferType innerProof)
          | throwError "unexpected injectivity of {innerType}"
        withLocalDeclD `h premise fun h =>
          mkLambdaFVars #[b, c, h] (mkApp3 eq b c (mkApp innerProof h))
    withLocalDeclD `b type fun b => withLocalDeclD `b' type fun b' => do
      let (x, x') := (mkApp projection b, mkApp projection b')
      let .forallE _ premise _ _ ← whnfR (← Meta.instantiateForall (← inferType innerE) #[x, x'])
        | throwError "unexpected injectivity of {innerType}"
      withLocalDeclD `h premise fun h =>
        mkLambdaFVars #[b, b', h] <| mkAppN (mkConst ``congrArg [innerLevel, level])
          #[innerType, type, x, x', constructor, mkApp3 innerE x x' h]

/-- The right-nested tuple of `values` (`Unit.unit` without values). -/
def tupleOf : List Expr → MetaM Expr
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: rest => do mkAppM ``Prod.mk #[x, ← tupleOf rest]

/-- The binder of the next `∀` of `type`, instantiated with `value`. -/
def instantiateNext (type value : Expr) : MetaM Expr := do
  let .forallE _ _ body _ ← whnfR type | throwError "not a `∀`: {type}"
  return body.instantiate1 value

/-- The scalar signature of a function `f` whose parameters and result are `LeanScalar`s: the
scalars of its parameters and of its result, the right-nested tuple type of its parameters, the
encoding `enc = fun a => [encode a.1, ...]` of a tuple as the `Runtime.Scalar`s of the impure
parameters, the encoding `res = fun b => encode b` of a result and `fn = fun a => f a.1 ...`. -/
structure ScalarSignature where
  /-- The scalars of the parameters, in order. -/
  scalars : Array LeanScalar
  /-- The scalar of the result. -/
  result : LeanScalar
  /-- The result type. -/
  resultType : Expr
  /-- The right-nested tuple type of the parameters (`Unit` without parameters). -/
  inputType : Expr
  /-- `fun a => [encode a.1, ...]`. -/
  enc : Expr
  /-- `fun b => encode b`. -/
  res : Expr
  /-- `fun a => f a.1 ...`. -/
  fn : Expr

/-- The signature of a function `f` whose parameters are `LeanScalar`s: the scalars of its
parameters, its result type, the right-nested tuple type of its parameters, the encoding
`enc = fun a => [encode a.1, ...]` of a tuple as the `Runtime.Scalar`s of the impure parameters
and `fn = fun a => f a.1 ...` (at a `smallInt` or a `smallNat`, `a.1.val`: `LeanScalar.value`). -/
structure ParameterSignature where
  /-- The scalars of the parameters, in order. -/
  scalars : Array LeanScalar
  /-- The result type. -/
  resultType : Expr
  /-- The right-nested tuple type of the parameters (`Unit` without parameters). -/
  inputType : Expr
  /-- `fun a => [encode a.1, ...]`. -/
  enc : Expr
  /-- `fun a => f a.1 ...`. -/
  fn : Expr

/-- The compiler can expose additional arguments under a result alias, as in
`UInt8 → ByteMap` with `ByteMap := UInt8 → UInt8`. Open the visible binders first, then
unfold the tail only up to the compiled arity. Keep all visible binders even when there
are too many, so the signature checks still reject an arity mismatch. -/
def withParameterBinders {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    {α : Type} (type : Expr) (arity : Nat) (k : Array Expr → Expr → m α) : m α :=
  forallTelescope type fun xs result =>
    if xs.size < arity then
      forallBoundedTelescope result (some (arity - xs.size)) fun ys => k (xs ++ ys)
    else k xs result

/-- The parameter signature of the Lean function `fn` of type `type` (a constant `f.{u, ...}`, or
a function of the parameters of `f` that are not erased, `withErasedParameters`) with the impure
parameters `parameters` (`ParameterSignature`), or why it has none: a parameter is neither a
`LeanScalar` nor an `Int` (a `LeanScalar.smallInt`), the impure parameters are not those of the
Lean parameters (`LeanScalar.fitsImpure`: the rows of the scalars, an object for an `Int` and,
at `taggedNat`, for a `Nat`), or
the result type depends on the parameters. A reducible type (`DecidableEq α`) is unfolded to its
binders first, and a result `Decidable p` is the `Bool` `decide p` (`fn` is then `decide p` of the
application), which is how Lean's compiler represents a `Decidable`. An implicit parameter is a
component of the input tuple like an explicit one (`fn` applies to every argument). At `taggedNat`,
which only the call route sets (`scalarSignatureWith?`), a `Nat` parameter whose impure parameter is
an object is a `LeanScalar.smallNat`; `parameterSignatureOf?` is this function at `false`. -/
def parameterSignatureWith? (taggedNat : Bool) (fn type : Expr) (parameters : List (Param .impure)) :
    MetaM (Except String ParameterSignature) := do
  -- a reducible type such as `DecidableEq α` is the type of its binders
  let type ← match type.getAppFn.constName? with
    | some head => if ← isReducible head then whnfR type else pure type
    | none => pure type
  withParameterBinders type parameters.length fun xs result => do
    let mut scalars := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      -- `Int`, or `@& Int` (the annotation `borrowed` of a borrowed parameter)
      if decl.type.consumeMData.isConstOf ``Int then
        scalars := scalars.push LeanScalar.smallInt
        continue
      -- `Nat` or `@& Nat`, at the call route only (`taggedNat`)
      if taggedNat && decl.type.consumeMData.isConstOf ``Nat then
        scalars := scalars.push LeanScalar.smallNat
        continue
      -- Erased propositions are already in scope. A dependency on a runtime
      -- parameter would require a dependent input tuple.
      let type := decl.type.consumeMData
      if type.isAppOfArity ``Decidable 1 && !xs.any (type.containsFVar ·.fvarId!) then
        scalars := scalars.push (.decision type.appArg!)
        continue
      let some scalar ← LeanScalar.ofType? decl.type
        | return .error s!"the parameter {decl.userName} has the type {← ppExpr decl.type}, \
            which is not Bool, an unsigned integer type or an enumeration"
      scalars := scalars.push scalar
    unless parameters.length == scalars.size &&
        (parameters.zip scalars.toList).all fun (parameter, scalar) =>
          scalar.fitsImpure parameter.type do
      return .error "the impure parameters are not the rows of the Lean parameters"
    -- a `Decidable p` result is the `Bool` `decide p`, as Lean's compiler represents it
    let decidable? := if result.isAppOfArity ``Decidable 1 then some result.appArg! else none
    let result := if decidable?.isSome then mkConst ``Bool else result
    if result.hasFVar then return .error "the result type depends on the parameters"
    let types := scalars.toList.map LeanScalar.leanType
    let inputType ← match types with
      | [] => pure (mkConst ``Unit)
      | _ => types.dropLast.foldrM (fun t rest => mkAppM ``Prod #[t, rest]) types.getLast!
    let scalarType := mkConst ``CertiLean.Runtime.Scalar
    let (encE, fE) ← withLocalDeclD `a inputType fun a => do
      let parts ← if xs.isEmpty then pure #[] else
        Tactic.Header.tupleComponents a xs.size
      let arguments ← mkListLit scalarType
        ((parts.toList.zip scalars.toList).map fun (x, scalar) => scalar.encode x)
      let values := (parts.toList.zip scalars.toList).map fun (x, scalar) => scalar.value x
      let applied := (mkAppN fn values.toArray).headBeta
      let applied := match decidable? with
        | some p => mkApp2 (mkConst ``Decidable.decide) (p.replaceFVars xs values.toArray) applied
        | none => applied
      return (← mkLambdaFVars #[a] arguments, ← mkLambdaFVars #[a] applied)
    return .ok ⟨scalars, result, inputType, encE, fE⟩

/-- The parameter signature of `fn` (`parameterSignatureWith?` without `smallNat` parameters): a
`Nat` parameter has none. -/
def parameterSignatureOf? (fn type : Expr) (parameters : List (Param .impure)) :
    MetaM (Except String ParameterSignature) :=
  parameterSignatureWith? false fn type parameters

/-- Why the total correctness routes over the source model take no statement of a signature with the
parameter scalars `scalars`: a parameter is a small `Int` (`LeanScalar.smallInt`), whose argument
is the scalar object of a tagged value of the source model and not a scalar of it; the call route
(`Calls.computesTheoremAt`), whose statements are at Clight, takes it. -/
def LeanScalar.intParameter? (scalars : Array LeanScalar) : Option String :=
  if scalars.any (·.isSmallInt) then
    some "an Int parameter is the scalar object of a small Int, an argument of the call route \
      only and not a scalar of the source model"
  else none

/-- The parameter signature of `f` with the impure parameters `parameters`
(`parameterSignatureOf?` of `f.{u, ...}` at its own level parameters, which the statements built
from `fn` then quantify), or why `f` has none. -/
def parameterSignature? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Except String ParameterSignature) := do
  let f := specName (← getEnv) f
  let some info := (← getEnv).find? f | return .error s!"{f} is not a declaration"
  parameterSignatureOf? (mkConst f (info.levelParams.map .param)) info.type parameters

/-- Whether the compiler erases a parameter of the type `type`: a type, a type former or a proof
(an instance of a `Prop`-valued class included). Its impure parameter has the type `lcErased`, and
its C argument is `lean_box(0)`. -/
def erasedParameter (type : Expr) : MetaM Bool := do
  return (← isTypeFormerType type) || (← isProp type)

/-- Runs `k` on the erased parameters (`erasedParameter`) of `f` with the impure parameters
`parameters`, as local variables, on `slots`, for each impure parameter whether it is erased
(`lcErased`), on `fn = fun x₁ ... => f.{u, ...} ...`, which applies `f` to every argument, of the
parameters `x₁ ...` that are not erased, on its type and on the impure parameters of the
`x₁ ...`; or why there is no such split: the type of an erased parameter depends on a parameter
that is not erased, or the erased impure parameters are not those of the erased Lean parameters. -/
def withErasedParameters {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m]
    {α : Type} (f : Name) (parameters : List (Param .impure))
    (k : Array Expr → List Bool → Expr → Expr → List (Param .impure) → m α) :
    m (Except String α) := do
  let f := specName (← (getEnv : MetaM Environment)) f
  let some info := (← (getEnv : MetaM Environment)).find? f
    | return .error s!"{f} is not a declaration"
  withParameterBinders info.type parameters.length fun xs result => do
    let mut erased := #[]
    let mut kept := #[]
    let mut leanSlots := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let isErased ← erasedParameter decl.type
      if isErased then
        if kept.any (decl.type.containsFVar ·.fvarId!) then
          return .error s!"the type of the erased parameter {decl.userName} depends on a \
            parameter that is not erased"
        erased := erased.push x
      else
        kept := kept.push x
      leanSlots := leanSlots.push isErased
    let slots := parameters.map (·.type.isConstOf ``lcErased)
    unless slots == leanSlots.toList do
      return .error "the erased impure parameters are not those of the erased Lean parameters"
    let fn ← mkLambdaFVars kept (mkAppN (mkConst f (info.levelParams.map .param)) xs)
    let type ← mkForallFVars kept result
    return .ok (← k erased slots fn type (parameters.filter (!·.type.isConstOf ``lcErased)))

/-- The scalar signature of a parameter signature (`ScalarSignature`), or why it has none: the
result is not a `LeanScalar`. -/
def ParameterSignature.scalarSignature? (signature : ParameterSignature) :
    MetaM (Except String ScalarSignature) := do
  let result := signature.resultType
  let some resultScalar ← LeanScalar.ofType? result
    | return .error s!"the result type {← ppExpr result} is not Bool, an unsigned integer type \
        or an enumeration"
  let resE ← withLocalDeclD `b result fun b => mkLambdaFVars #[b] (resultScalar.encode b)
  return .ok ⟨signature.scalars, resultScalar, result, signature.inputType, signature.enc, resE,
    signature.fn⟩

/-- The scalar signature of `f` with the impure parameters `parameters` (`ScalarSignature`), or
why `f` has none: it has no parameter signature (`parameterSignature?`), or the result is not a
`LeanScalar`. At `taggedNat` (the call route's callees, `CallGraph.nodeOf?`) a `Nat` parameter is
a `LeanScalar.smallNat` (`parameterSignatureWith?`), and at `taggedResult` (those callees that are
not the root) a `Nat` result is a `LeanScalar.taggedNatResult`; `scalarSignature?` is this function
at `false`. -/
def scalarSignatureWith? (taggedNat : Bool) (f : Name) (parameters : List (Param .impure))
    (taggedResult : Bool := false) :
    MetaM (Except String ScalarSignature) := do
  let f := specName (← getEnv) f
  let some info := (← getEnv).find? f | return .error s!"{f} is not a declaration"
  let signature ← match ← parameterSignatureWith? taggedNat
      (mkConst f (info.levelParams.map .param)) info.type parameters with
    | .error reason => return .error reason
    | .ok signature => pure signature
  let result := signature.resultType
  let some resultScalar ← if taggedResult && result.isConstOf ``Nat then
        pure (some LeanScalar.taggedNatResult)
      else LeanScalar.ofType? result
    | return .error s!"the result type {← ppExpr result} is not Bool, an unsigned integer type \
        or an enumeration"
  let resE ← withLocalDeclD `b result fun b => mkLambdaFVars #[b] (resultScalar.encode b)
  return .ok ⟨signature.scalars, resultScalar, result, signature.inputType, signature.enc, resE,
    signature.fn⟩

/-- The scalar signature of `f` (`scalarSignatureWith?` without `smallNat` parameters), or why `f`
has none: it has no parameter signature (`parameterSignature?`), or the result is not a
`LeanScalar`. -/
def scalarSignature? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Except String ScalarSignature) :=
  scalarSignatureWith? false f parameters

/-- Whether `f` has a scalar signature once its erased parameters (`withErasedParameters`) are
quantified, with the impure parameters `parameters`: the number of its erased parameters (`0` when
it has a scalar signature, `scalarSignature?`), or why it has none, the first reason after the
erased parameters (a parameter that is not erased is not a `LeanScalar`, the impure parameters are
not its rows, the result type is not a `LeanScalar` or depends on the parameters, or the type of
an erased parameter depends on a parameter that is not erased). Without erased parameters, the
reason is that of `scalarSignature?`. -/
def erasedScalarSignature? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Except String Nat) := do
  let reason ← match ← scalarSignature? f parameters with
    | .ok _ => return .ok 0
    | .error reason => pure reason
  let some info := (← getEnv).find? f | return .error reason
  let erasedCount ← withParameterBinders info.type parameters.length fun xs _ =>
    xs.foldlM (fun n x => return if ← erasedParameter (← x.fvarId!.getType) then n + 1 else n) 0
  if erasedCount == 0 then return .error reason
  let split ← withErasedParameters f parameters fun _ _ fn type kept => do
    match ← parameterSignatureOf? fn type kept with
    | .error reason => return .error reason
    | .ok signature => return (← signature.scalarSignature?).map fun _ => erasedCount
  return match split with
    | .ok result => result
    | .error reason => .error reason

/-- Whether the type of `f` has a `Char` (`LeanScalar.char`). The line route keeps a body that
reaches such a definition: the call route decides a branch only by a `Bool` or enumeration
parameter (`casesProve`), not by a `Char` comparison, and it then may give the total of the body. -/
def charSignature (f : Name) : MetaM Bool := do
  let some info := (← getEnv).find? f | return false
  return (info.type.find? (·.isConstOf ``Char)).isSome

/-- The scope of a statement of `f.certified.total` over `runtime` for the scalar signature of `f`:
the argument and output representations retain the exact arithmetic domains. -/
def ScalarSignature.scope (signature : ScalarSignature) (runtime : TotalRuntime) : TotalScope :=
  { runtime, output :=
      if signature.resultType == LeanScalar.nonnegativeInt.leanType then .nonnegativeInt
      else if signature.result.isSmallInt then .smallInt else .scalar
    inputs := signature.scalars.toList.map fun scalar =>
      if scalar.isAdditive then .additiveInt else
      if scalar.isRestrictedNat then .restrictedNatToInt else if scalar.isSignedNat then .natToInt else
      if scalar.isSmallInt then .smallInt else if scalar.isSmallNat then .taggedNat else .scalar }

/-- A proof of `∀ b b' : type, b = b'` for a type `type : Type` with one element, or `none` when
it is not found: `type` is an inductive type without indices with one constructor, and the proof
is `rfl`, or `cases` on the first element and `rfl` (by the definitional equality of the elements
of a structure without fields, of proofs and the eta rule of structures). A type with several
elements, such as a structure with a field of type `Prop`, has none. -/
def singleValued? (type : Expr) : Elab.TermElabM (Option Expr) := do
  unless ← isDefEq (← inferType type) (mkSort Level.one) do return none
  let .const typeName _ := (← whnfD type).getAppFn | return none
  let .inductInfo info ← getConstInfo typeName | return none
  unless info.ctors.length == 1 && info.numIndices == 0 do return none
  let goal ← withLocalDeclD `b type fun b => withLocalDeclD `b' type fun b' => do
    mkForallFVars #[b, b'] (← mkEq b b')
  let saved ← saveState
  try
    let proof ← Elab.Term.withoutErrToSorry do
      let proof ← Elab.Term.elabTermEnsuringType
        (← `(by intro b b'; first | exact rfl | (cases b; exact rfl))) goal
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    if proof.hasExprMVar || proof.hasSorry then
      saved.restore
      return none
    return some proof
  catch _ =>
    -- No record: a type with more than one value has no such proof.
    saved.restore
    return none

/--
The statement, proof and scope (every runtime interface, scalar arguments, a scalar, tagged
`Nat` or singleton result) of
`f.certified.total` (`Source.Claim.totalCorrect_of_refines_denote`) for the certified scalar body
`code` of `f` with the parameters `parameters` (the constant `paramsE`), the Clight function
`functionE` of the program `programE`, the fragment `fragmentE` and the refinement `refinesE`, or
why there is none. `callFree` is whether the body of the Clight function is call-free
(`Clight.Statement.callFree`, computed by the caller on the lowered function; the kernel checks it
again in the proof). The statement is
`∀ runtime, TotalCorrect (clightSystem programE runtime functionE)
(clightCallInputs programE runtime fun a => List.map scalarValue [...])
(clightOutputs programE runtime (fun b => scalarValue (...)) inj) fun a => f a.1 ...`.
The readback equation is proved on each constructor of the `Bool` and enumeration parameters by
`Eq.refl` (`reflLeaf`), or with `normalize` by `normalizedLeaf`, which first rewrites its right
side with the representation and readback equations `readbackLemmas`. For a `Nat` result the
theorem is `Source.Claim.totalCorrect_of_refines_denote_nat`, with the outputs
`clightValueOutputs programE runtime (MemRep.nat.holds Memory.empty) _` (the tagged value
`.long (taggedWord n)` with `n < 2 ^ 63`, scope output `.taggedNat`) and the readback equation
`... = some (.tagged (f a))`; `callFree` is not needed. For a singleton result
`Source.Claim.totalCorrect_of_refines_denote_single` checks both uniqueness and a tagged zero
readback, with scope output `.single`. A signature with a small `Int` parameter
has none (`LeanScalar.intParameter?`).
-/
def totalTheorem? (f : Name) (parameters : List (Param .impure)) (callFree : Bool)
    (programE functionE paramsE codeE fragmentE refinesE : Expr) (normalize : Bool := false) :
    Elab.TermElabM (Except String TotalStatement) := do
  let parameterSignature ← match ← parameterSignature? f parameters with
    | .error reason => return .error reason
    | .ok signature => pure signature
  if let some reason := LeanScalar.intParameter? parameterSignature.scalars then
    return .error reason
  -- A `Nat` result: `Source.Claim.totalCorrect_of_refines_denote_nat`, without `callFree`.
  let natResult := parameterSignature.resultType.isConstOf ``Nat
  let (signature?, unique?, view?) ← if natResult then pure (none, none, none) else
    match ← scalarSignature? f parameters with
    | .error reason =>
      if let some unique ← singleValued? parameterSignature.resultType then
        pure (none, some unique, none)
      else
        let some view ← numberOf? parameterSignature.resultType | return .error reason
        pure (none, none, some view)
    | .ok signature => pure (some signature, none, none)
  unless signature?.isNone || callFree do return .error "the Clight body has a call or a builtin"
  let signature := parameterSignature
  let scalars := signature.scalars
  let result := signature.resultType
  let splits := scalars.toList.filterMap LeanScalar.cases?
  let leaves := splits.foldl (fun n (_, constructors) => n * constructors.length) 1
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let types := scalars.toList.map LeanScalar.leanType
  let inputType := signature.inputType
  let (encE, fE) := (signature.enc, signature.fn)
  let contractE := mkApp (mkConst ``Fragment.Contract) fragmentE
  let holdsE := mkApp (mkConst ``Fragment.contract_literalPrimitives) fragmentE
  let hbodyE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let (theoremE, given, scope) ← match signature?, unique? with
    | some scalarSignature, _ =>
      pure (mkConst ``Source.Claim.totalCorrect_of_refines_denote,
        #[inputType, result, programE, functionE, paramsE, codeE, contractE, refinesE, holdsE,
          encE, scalarSignature.res, ← scalarSignature.result.injective, fE, hbodyE],
        scalarSignature.scope .every)
    | none, some unique =>
      pure (mkConst ``Source.Claim.totalCorrect_of_refines_denote_single,
        #[inputType, result, programE, functionE, paramsE, codeE, contractE, refinesE, holdsE,
          encE, unique, fE],
        { runtime := .every, inputs := scalars.toList.map fun _ => .scalar, output := .single })
    | none, none =>
      if let some (index, inj) := view? then
        pure (mkConst ``Source.Claim.totalCorrect_of_refines_denote_indexed,
          #[inputType, result, programE, functionE, paramsE, codeE, contractE, refinesE, holdsE,
            encE, index, inj, fE],
          { runtime := .every, inputs := scalars.toList.map fun _ => .scalar, output := .taggedNat })
      else pure (mkConst ``Source.Claim.totalCorrect_of_refines_denote_nat,
        #[inputType, programE, functionE, paramsE, codeE, contractE, refinesE, holdsE, encE, fE],
        { runtime := .every, inputs := scalars.toList.map fun _ => .scalar,
          output := .taggedNat })
  let typedType ← Meta.instantiateForall (← inferType theoremE) given
  -- typed
  let .forallE _ typedDomain _ _ := typedType | return .error "unexpected statement"
  let .forallE aName aType typedEq _ := typedDomain | return .error "unexpected statement"
  let some (listType, _, typedRight) := typedEq.eq? | return .error "unexpected statement"
  let .const _ [listLevel] := typedEq.getAppFn | return .error "unexpected statement"
  let typedE := Expr.lam aName aType (mkApp2 (mkConst ``Eq.refl [listLevel]) listType typedRight)
    .default
  let scopedType ← instantiateNext typedType typedE
  -- hscoped
  let hscopedE := hbodyE
  let readbackType ← instantiateNext scopedType hscopedE
  -- readback
  let .forallE _ readbackDomain _ _ := readbackType | return .error "unexpected statement"
  let .forallE _ _ readbackBody _ := readbackDomain | return .error "unexpected statement"
  let binders := (List.range scalars.size).zip types |>.map fun (i, type) =>
    (Name.mkSimple s!"x{i}", fun _ => pure type)
  let readbackE ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← Core.betaReduce (readbackBody.instantiate1 (← tupleOf ys.toList))
    let caseSplits := (ys.toList.zip scalars.toList).filterMap fun (y, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (y, casesOn, constructors)
    let leaf := if normalize then normalizedLeaf f else reflLeaf
    let curried ← mkLambdaFVars ys (← casesProve leaf goal caseSplits)
    withLocalDeclD `a inputType fun a => do
      let parts ← if scalars.isEmpty then pure #[] else Tactic.Header.tupleComponents a scalars.size
      mkLambdaFVars #[a] (mkAppN curried parts)
  let conclusion ← instantiateNext readbackType readbackE
  let .forallE runtimeName runtimeType _ _ := conclusion | return .error "unexpected statement"
  let (type, value) ← withLocalDeclD runtimeName runtimeType fun runtime => do
    let type ← Core.betaReduce (← instantiateNext conclusion runtime)
    let value := mkAppN theoremE (given ++ #[typedE, hscopedE, readbackE, runtime])
    return (← mkForallFVars #[runtime] type, ← mkLambdaFVars #[runtime] value)
  return .ok { type, value, scope }

/-- A refinement of the module route, `ModuleCallRefines program P function declaration code`,
whose declarations `P` are `members.map Closing.Input.declaration` for a list literal of members
(`Closing.Input`s, the input of `f` first). -/
structure ModuleRefinement where
  /-- The program. -/
  program : Expr
  /-- The declarations `P` of the module. -/
  declarations : Expr
  /-- The Clight function. -/
  function : Expr
  /-- The declaration of `f`. -/
  declaration : Expr
  /-- The body of the declaration. -/
  code : Expr
  /-- The list literal of the members. -/
  membersList : Expr
  /-- The members, in order. -/
  members : List Expr
  /-- The first member, the input of `f`. -/
  first : Expr
  /-- The predicate of the results of `ClightCallRun` in the refinement. -/
  resultTyped : Expr

/-- The parts of the refinement `refinesE` of the module route (`ModuleRefinement`), or why it is
not one. -/
def ModuleRefinement.of? (refinesE : Expr) : MetaM (Except String ModuleRefinement) := do
  let refinesType ← inferType refinesE
  unless refinesType.isAppOfArity ``ModuleCallRefines 5 do
    return .error "the refinement is not a `ModuleCallRefines`"
  let #[programE, declarationsE, functionE, declarationE, codeE] := refinesType.getAppArgs
    | return .error "unexpected refinement"
  unless declarationsE.isAppOfArity ``List.map 4 do
    return .error "the declarations of the module are not the declarations of its members"
  let membersE := declarationsE.appArg!
  let some (_, members) := membersE.listLit? | return .error "the members are not a list literal"
  let some first := members.head? | return .error "the module has no member"
  -- `ModuleCallRefines` unfolds to `ModuleCallRefinesAt` at the dispatcher, and that to a `∀`
  let unfolded ← whnfD refinesType
  unless unfolded.isForall do return .error "unexpected refinement"
  let resultTyped? ← forallTelescope unfolded fun _ body => pure body.getAppArgs[4]?
  let some resultTypedE := resultTyped? | return .error "unexpected refinement"
  if resultTypedE.hasFVar then return .error "unexpected refinement"
  return .ok ⟨programE, declarationsE, functionE, declarationE, codeE, membersE, members, first,
    resultTypedE⟩

/-- The C names of the members of a module refinement. -/
def ModuleRefinement.names (module : ModuleRefinement) : List Expr :=
  module.members.map fun member =>
    mkApp (mkConst ``EmitC.Surface.FunctionDefinition.name)
      (mkApp (mkConst ``Closing.Input.definition) member)

/-- The proof `declaration ∈ P` of a module refinement: the declaration of its first member. -/
def ModuleRefinement.memProof (module : ModuleRefinement) : MetaM Expr := do
  let memInputs ← mkAppOptM ``List.mem_cons_self
    #[mkConst ``Closing.Input, module.first, module.membersList.appArg!]
  mkAppOptM ``List.mem_map_of_mem
    #[none, none, none, none, mkConst ``Closing.Input.declaration, memInputs]

/-- A proof of `domain`, the premise `NamedFunctions program names function` of total correctness, at the
first name of the list literal `namesE`, whose definition the kernel checks to be `function`. -/
def firstNamedFunction? (namesE domain : Expr) : MetaM (Except String Expr) := do
  let .app (.app (.const ``Exists [level]) nameType) named ← whnfD domain
    | return .error "unexpected statement"
  let some (_, firstName :: _) := namesE.listLit? | return .error "unexpected names"
  let conjunction := (mkApp named firstName).headBeta
  let memName ← mkAppOptM ``List.mem_cons_self #[mkConst ``String, firstName, namesE.appArg!]
  return .ok <| mkApp4 (mkConst ``Exists.intro [level]) nameType named firstName
    (mkApp4 (mkConst ``And.intro) conjunction.appFn!.appArg! conjunction.appArg! memName
      (← reflLeaf conjunction.appArg!))

/-- The first list of C names of `candidates` (quoted) for which the kernel accepts
`Source.Claim.namesClosedCheck program externals names = true` at the program `programE` and the
external names `externalsE`, quoted as a list, with the proof of that equation (an auxiliary
lemma, one kernel evaluation per candidate tried); `none` when the kernel accepts none. -/
def namesClosedProof? (programE externalsE : Expr) (candidates : List (List Expr)) :
    MetaM (Option (Expr × Expr)) := do
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  for names in candidates do
    let namesE ← mkListLit (mkConst ``String) names
    let checkType ← mkEq
      (mkAppN (mkConst ``Source.Claim.namesClosedCheck) #[programE, externalsE, namesE])
      (mkConst ``Bool.true)
    let checked? ← try
        some <$> mkAuxLemmaSync [] checkType trueEq
      catch error =>
        stepFails (.mkSimple "closed C names") error
        pure none
    if let some checkName := checked? then
      return some (namesE, mkConst checkName)
  return none

/-- The C names whose definitions the closure of a module refinement takes, quoted as a list, with
the proof of `Source.Claim.namesClosedCheck program externals names = true` at the external names
`externalsE`: the C names of the members (`ModuleRefinement.names`) by `Eq.refl` when
`headerSymbols` is empty; else the members alone, then the members with the C names
`headerSymbols` of the functions of `lean.h` with a header row that the bodies of the C file call
(`Calls.lineHeaders`, such as `lean_uint16_sub`), the first that the kernel accepts
(`namesClosedProof?`); `none` when it accepts neither. -/
def ModuleRefinement.closedNames? (module : ModuleRefinement) (externalsE : Expr)
    (headerSymbols : List String) : MetaM (Option (Expr × Expr)) := do
  if headerSymbols.isEmpty then
    let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    return some (← mkListLit (mkConst ``String) module.names, trueEq)
  namesClosedProof? module.program externalsE
    [module.names, module.names ++ headerSymbols.map mkStrLit]

/-- The encoding (`Source.Claim.Encoding`) of a result type read from the final memory, and the
depth at which `Source.Claim.Image.read?` reads its image: `Bool`, `UInt8`, `UInt16`, `UInt32`,
`Char` and `Nat` as tagged values (depth 1), and `Option` and products of such types as
constructor objects (one more than their deepest field); `none` for any other type. -/
partial def resultEncoding? (type : Expr) : Option (Expr × Nat) :=
  match type.consumeMData with
  | .const ``Bool [] => some (mkConst ``Source.Claim.Encoding.bool, 1)
  | .const ``UInt8 [] => some (mkConst ``Source.Claim.Encoding.uint8, 1)
  | .const ``UInt16 [] => some (mkConst ``Source.Claim.Encoding.uint16, 1)
  | .const ``UInt32 [] => some (mkConst ``Source.Claim.Encoding.uint32, 1)
  | .const ``Char [] => some (mkConst ``Source.Claim.Encoding.char, 1)
  | .const ``Nat [] => some (mkConst ``Source.Claim.Encoding.nat, 1)
  | .app (.const ``Option _) inner => do
    let (encoding, depth) ← resultEncoding? inner
    return (mkApp2 (mkConst ``Source.Claim.Encoding.option) inner encoding, depth + 1)
  | .app (.app (.const ``Prod _) first) second => do
    let (left, depth) ← resultEncoding? first
    let (right, depth') ← resultEncoding? second
    return (mkApp4 (mkConst ``Source.Claim.Encoding.prod) first second left right,
      max depth depth' + 1)
  | _ => none

/--
The statement, proof and scope (`EndToEnd.dispatcher`, scalar arguments, a constructor read from
the final memory) of `f.certified.total` through the module route
(`Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars`) for `f` with the parameter
signature `signature`, whose result type is an `Option` or a product with the encoding
`encodingE` read at the depth `depth` (`resultEncoding?`), from the refinement `module` of the
module route (`refinesE`), or why there is none. The statement is over `clightMemorySystem` (the
outcome is the returned value and the final memory) in the runtime interface `dispatcher program`
only, with the outputs `MemRep.image dispatcherIds encodingE`. The C functions of the members,
with `lean_box` if the members alone are not closed, and then also with the functions of `lean.h`
with a header row `headerSymbols` that the C file calls (`namesClosedProof?`), are closed under
calls into themselves and
into the payloads `lean_alloc_ctor` and `lean_ctor_set` of the generated runtime, and
`lean_box_uint32` if they are not closed without it and the program defines it as the boxing of
a `uint32` (`externalCallsClosed_of_names` from `namesClosedCheck`, which the kernel checks once
for each candidate list, `payloadExternals_of_namedFundefs` and
`payloadExternals_cons_boxUInt32`); the bodies of the module have lexically
scoped join points (`bodiesScopedCheck`) and the scalars of the arguments are fixed by the casts
to the C parameter types (`argumentsCasted_of_entryCheck`), each by one kernel evaluation; the
readback equation, that the image (`Image.read?`) of the result of the declaration under the
closed calls of the module in its final state is the image of `f a`, is proved on each
constructor of the `Bool` and enumeration parameters by `Eq.refl` at the fuel of the number of
members and the depth `depth`.
-/
def moduleObjectTotalTheorem? (signature : ParameterSignature) (encodingE : Expr) (depth : Nat)
    (refinesE : Expr) (module : ModuleRefinement)
    (generated? : Option (Expr × Expr × Expr) := none) (headerSymbols : List String := []) :
    Elab.TermElabM (Except String TotalStatement) := do
  let splits := signature.scalars.toList.filterMap LeanScalar.cases?
  let leaves : Nat := splits.foldl (fun n (_, constructors) => n * constructors.length) 1
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let programE := module.program
  let idsE := mkConst ``dispatcherIds
  let runtimeE := match generated? with
    | some (baseE, _) =>
      mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) baseE programE idsE
    | none => mkApp (mkConst ``dispatcher) programE
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let stringType := mkConst ``String
  -- body
  let bodyHead := match generated? with
    | some (_, _, refinesAtE) => mkAppN (mkConst ``Source.Claim.ClosedBody.ofModuleCallRefinesAt)
      #[programE, runtimeE, idsE, module.declarations, module.function, module.declaration,
        module.code, refinesAtE]
    | none => mkAppN (mkConst ``Source.Claim.ClosedBody.ofModuleCallRefines)
      #[programE, module.declarations, module.function, module.declaration, module.code, refinesE]
  let bodyHead := mkApp bodyHead (← module.memProof)
  let .forallE _ valueDomain _ _ ← whnfR (← inferType bodyHead)
    | return .error "unexpected statement"
  let bodyE := mkApp3 bodyHead (← reflLeaf valueDomain)
    (mkApp2 (mkConst ``Source.Claim.joinsScoped_of_bodiesScopedCheck) module.declarations trueEq)
    trueEq
  -- closed: the C names of the members, then with `lean_box`; the externals `lean_alloc_ctor`
  -- and `lean_ctor_set`, then with `lean_box_uint32` when the program defines it as the boxing
  -- of a `uint32` (one kernel check of its definition)
  let baseExternalsE ← mkListLit stringType [mkStrLit "lean_alloc_ctor", mkStrLit "lean_ctor_set"]
  let boxHead := mkApp2 (mkConst ``Source.Claim.payloadExternals_cons_boxUInt32) programE
    baseExternalsE
  let .forallE _ boxDomain _ _ ← whnfR (← inferType boxHead)
    | return .error "unexpected statement"
  let extras := [[], [mkStrLit "lean_box"]]
  let candidates := extras.map (module.names ++ ·) ++
    if headerSymbols.isEmpty then [] else
      extras.map (module.names ++ · ++ headerSymbols.map mkStrLit)
  let mut closure? : Option (Expr × Expr × Expr × Option Expr) := none
  for boxed in [false, true] do
    let mut boxProof? : Option Expr := none
    if boxed then
      boxProof? ← try
          some <$> mkConst <$> mkAuxLemmaSync [] boxDomain (← reflLeaf boxDomain)
        catch error =>
          stepFails (.mkSimple "boxing of a UInt32") error
          pure none
      if boxProof?.isNone then break
    let externalsE ← if boxed then mkAppM ``List.cons #[mkStrLit "lean_box_uint32", baseExternalsE]
      else pure baseExternalsE
    if let some (namesE, checkE) ← namesClosedProof? programE externalsE candidates then
      closure? := some (externalsE, namesE, checkE, boxProof?)
      break
  let some (externalsE, namesE, checkE, boxProof?) := closure?
    | return .error "the C functions of the module, with or without `lean_box` and the \
        header-table functions they call, are not closed under calls into themselves, \
        `lean_alloc_ctor`, `lean_ctor_set` and `lean_box_uint32`"
  let payloadHead := mkApp (mkConst ``Source.Claim.payloadExternals_of_namedFundefs) programE
  let .forallE _ allocDomain allocBody _ ← whnfR (← inferType payloadHead)
    | return .error "unexpected statement"
  let allocE ← reflLeaf allocDomain
  let .forallE _ setDomain _ _ ← whnfR (allocBody.instantiate1 allocE)
    | return .error "unexpected statement"
  let baseExternalE := mkApp2 payloadHead allocE (← reflLeaf setDomain)
  let externalE := match boxProof? with
    | some boxProof => mkApp2 boxHead boxProof baseExternalE
    | none => baseExternalE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) module.first
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let closedE := mkAppN (mkConst ``Source.Claim.externalCallsClosed_of_names)
    #[programE, runtimeE, mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.Payload,
      externalsE, namesE, namesNodupE, checkE, externalE]
  let closedArgs := (← inferType closedE).getAppArgs
  unless closedArgs.size ≥ 3 do return .error "unexpected closure"
  let functionsE := closedArgs[closedArgs.size - 3]!
  let calleeE := closedArgs[closedArgs.size - 1]!
  -- hfunction: the first name
  let hfunctionDomain := mkApp functionsE module.function
  let hfunctionE ← match ← firstNamedFunction? namesE hfunctionDomain with
    | .error reason => return .error reason
    | .ok proof => pure proof
  -- typed
  let typesEq (a : Expr) : MetaM (Expr × Expr) := do
    let arguments := (mkApp signature.enc a).headBeta
    let left ← mkAppM ``List.map #[mkConst ``CertiLean.Runtime.Scalar.impureType, arguments]
    return (arguments, mkApp2 (mkConst ``Eq.refl [1]) (← inferType left) left)
  let typedE ← withLocalDeclD `a signature.inputType fun a => do
    mkLambdaFVars #[a] (← typesEq a).2
  let tail := #[bodyE, functionsE, calleeE, closedE, hfunctionE, signature.enc, encodingE,
    signature.fn, typedE]
  let (theoremE, given) := match generated? with
    | some (baseE, excludesE, _) =>
      (mkConst ``Source.Claim.totalCorrect_of_generatedRuntime_image_scalars,
        #[signature.inputType, signature.resultType, baseE, excludesE, programE, idsE,
          module.declarations, module.declaration, module.code, module.function] ++ tail)
    | none => (mkConst ``Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars,
        #[signature.inputType, signature.resultType, programE, module.declarations,
          module.declaration, module.code, module.function] ++ tail)
  let castedStep ← Meta.instantiateForall (← inferType theoremE) given
  -- casted
  let .forallE _ castedDomain _ _ := castedStep | return .error "unexpected statement"
  let castedE ← forallBoundedTelescope castedDomain (some 2) fun xs _ => do
    let #[a, memory] := xs | throwError "unexpected statement"
    let (arguments, typesE) ← typesEq a
    mkLambdaFVars xs (mkAppN (mkConst ``Source.Claim.argumentsCasted_of_entryCheck)
      #[module.first, trueEq, programE, runtimeE, memory, arguments, typesE])
  let readbackStep ← instantiateNext castedStep castedE
  -- readback
  let .forallE _ readbackDomain _ _ := readbackStep | return .error "unexpected statement"
  let .forallE _ _ readbackBody _ := readbackDomain | return .error "unexpected statement"
  let fuel := mkNatLit module.members.length
  let depthE := mkNatLit depth
  let leaf (goal : Expr) : MetaM Expr := do
    let .app (.app (.const ``Exists [level]) natType) body ← whnfR goal
      | throwError "not an existential: {goal}"
    let inner := (mkApp body fuel).headBeta
    let .app (.app (.const ``Exists [level']) natType') body' ← whnfR inner
      | throwError "not an existential: {inner}"
    let proof := mkApp4 (mkConst ``Exists.intro [level']) natType' body' depthE
      (← reflLeaf (mkApp body' depthE).headBeta)
    return mkApp4 (mkConst ``Exists.intro [level]) natType body fuel proof
  let scalars := signature.scalars
  let binders := (List.range scalars.size).zip (scalars.toList.map LeanScalar.leanType) |>.map
    fun (i, type) => (Name.mkSimple s!"x{i}", fun _ => pure type)
  let readbackE ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← Core.betaReduce (readbackBody.instantiate1 (← tupleOf ys.toList))
    let caseSplits := (ys.toList.zip scalars.toList).filterMap fun (y, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (y, casesOn, constructors)
    let curried ← mkLambdaFVars ys (← casesProve leaf goal caseSplits)
    withLocalDeclD `a signature.inputType fun a => do
      let parts ← if scalars.isEmpty then pure #[] else Tactic.Header.tupleComponents a scalars.size
      mkLambdaFVars #[a] (mkAppN curried parts)
  let type ← Core.betaReduce (← instantiateNext readbackStep readbackE)
  let value := mkAppN theoremE (given ++ #[castedE, readbackE])
  let inputs : List TotalRepresentation := scalars.toList.map fun _ => .scalar
  match generated? with
  | some (baseE, excludesE, _) =>
    let statement ← mkForallFVars #[baseE, excludesE] type
    let proof ← mkLambdaFVars #[baseE, excludesE] value
    return .ok ⟨statement, proof, { runtime := .generatedRuntime, inputs, output := .constructor }⟩
  | none =>
    return .ok { type, value, scope := { runtime := .dispatcher, inputs, output := .constructor } }

/--
The statement, proof and scope (`EndToEnd.dispatcher` or `GeneratedRuntime`, scalar arguments and
result) of `f.certified.total` through the module route (`Source.Claim.totalCorrect_of_closedBody`)
for `f` with the impure parameters `parameters`, from the refinement `refinesE` of the module
route, whose statement is `ModuleCallRefines program P function declaration code` over the
declarations `P` of a list literal of members (`Closing.Input`s, the input of `f` first), or why
there is none. Without `generated?` the runtime interface is `dispatcher program` and the
projection identifiers `dispatcherIds`, those of `ModuleCallRefines`, and the statement is about
that runtime interface only. With `generated? = some (base, excludes, refinesAt)`, where
`refinesAt` is the refinement of the module route at `GeneratedRuntime base program dispatcherIds`
(`ModuleCallRefinesAt`) for the local `base`, the statement is about that runtime interface for
every `base` (the scope `TotalRuntime.generatedRuntime`; `excludes` is used by a result read from
the final memory, `moduleObjectTotalTheorem?`). The C functions of the members, with the
functions of `lean.h` with a header row `headerSymbols` that the C file calls when the members
alone are not closed (`ModuleRefinement.closedNames?`), are closed under calls into themselves
with no external function (`externalCallsClosed_of_names` from `namesClosedCheck`), the bodies of
`P` have lexically scoped join points (`bodiesScopedCheck`) and the scalars of the arguments are
fixed by the casts to the C parameter types (`argumentsCasted_of_entryCheck`), each by one kernel
evaluation; the readback equation is proved on each constructor of the `Bool` and enumeration
parameters by `Eq.refl` at the fuel of the number of members. A signature with a small `Int`
parameter has none (`LeanScalar.intParameter?`).
-/
def moduleTotalTheorem? (f : Name) (parameters : List (Param .impure)) (refinesE : Expr)
    (headerSymbols : List String := []) (generated? : Option (Expr × Expr × Expr) := none) :
    Elab.TermElabM (Except String TotalStatement) := do
  if let .ok parameterSignature ← parameterSignature? f parameters then
    if let some reason := LeanScalar.intParameter? parameterSignature.scalars then
      return .error reason
  let signature ← match ← scalarSignature? f parameters with
    | .error reason =>
      -- a result of an `Option` or a product type, read from the final memory
      let .ok parameterSignature ← parameterSignature? f parameters | return .error reason
      let resultType := parameterSignature.resultType
      unless resultType.isAppOf ``Option || resultType.isAppOf ``Prod do return .error reason
      let some (encodingE, depth) := resultEncoding? resultType | return .error reason
      let module ← match ← ModuleRefinement.of? refinesE with
        | .error reason => return .error reason
        | .ok module => pure module
      return ← moduleObjectTotalTheorem? parameterSignature encodingE depth refinesE module
        (generated? := generated?) (headerSymbols := headerSymbols)
    | .ok signature => pure signature
  let splits := signature.scalars.toList.filterMap LeanScalar.cases?
  let leaves : Nat := splits.foldl (fun n (_, constructors) => n * constructors.length) 1
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let module ← match ← ModuleRefinement.of? refinesE with
    | .error reason => return .error reason
    | .ok module => pure module
  let programE := module.program
  let declarationsE := module.declarations
  let functionE := module.function
  let declarationE := module.declaration
  let codeE := module.code
  let members := module.members
  let first := module.first
  let resultTypedE := module.resultTyped
  -- in `GeneratedRuntime base program dispatcherIds` from the refinement there, or else in
  -- `dispatcher program` from `refinesE`
  let (runtimeE, refinesAtE) := match generated? with
    | some (baseE, _, refinesAtE) =>
      (mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime) baseE programE
        (mkConst ``dispatcherIds), refinesAtE)
    | none => (mkApp (mkConst ``dispatcher) programE, refinesE)
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let theoremE := mkConst ``Source.Claim.totalCorrect_of_closedBody
  let head := #[signature.inputType, signature.resultType, programE, runtimeE,
    mkConst ``dispatcherIds, declarationsE, declarationE, codeE, functionE, resultTypedE]
  let refinesStep ← Meta.instantiateForall (← inferType theoremE) head
  let runsE := mkAppN (mkConst ``ModuleCallRefinesAt.allArguments)
    #[programE, runtimeE, mkConst ``dispatcherIds, declarationsE, functionE, declarationE, codeE,
      refinesAtE, trueEq]
  -- mem
  let memE ← module.memProof
  let valueStep ← instantiateNext (← instantiateNext refinesStep runsE) memE
  -- value
  let .forallE _ valueDomain _ _ := valueStep | return .error "unexpected statement"
  let valueE ← reflLeaf valueDomain
  let closedStep ← instantiateNext valueStep valueE
  -- closed: the C names of the members, with the header-table functions they call when the
  -- members alone are not closed, with no external function
  let stringType := mkConst ``String
  let nilE := mkApp (mkConst ``List.nil [0]) stringType
  let some (namesE, checkE) ← module.closedNames? nilE headerSymbols
    | return .error "the C functions of the module, with or without the header-table functions \
        they call, are not closed under calls into themselves"
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) first
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  let noneE := Expr.lam `external (mkConst ``CompCert.V318.Clight.ExternalFunction)
    (mkConst ``False) .default
  let closedHead := mkAppN (mkConst ``Source.Claim.externalCallsClosed_of_names)
    #[programE, runtimeE, noneE, nilE, namesE, namesNodupE, checkE]
  let .forallE _ externalDomain _ _ ← whnfR (← inferType closedHead)
    | return .error "unexpected statement"
  let externalE ← elabProof (← `(fun _ member => (List.not_mem_nil member).elim)) externalDomain
  let closedE := mkApp closedHead externalE
  let closedArgs := (← inferType closedE).getAppArgs
  unless closedArgs.size ≥ 3 do return .error "unexpected closure"
  let functionsE := closedArgs[closedArgs.size - 3]!
  let functionalStep ← instantiateNext (← Meta.instantiateForall closedStep
    #[functionsE, closedArgs[closedArgs.size - 2]!, closedArgs[closedArgs.size - 1]!]) closedE
  -- functional
  let .forallE _ functionalDomain _ _ := functionalStep | return .error "unexpected statement"
  let functionalE ← elabProof (← `(fun outside => outside.elim)) functionalDomain
  let hfunctionStep ← instantiateNext functionalStep functionalE
  -- hfunction: the first name
  let .forallE _ hfunctionDomain _ _ := hfunctionStep | return .error "unexpected statement"
  let hfunctionE ← match ← firstNamedFunction? namesE hfunctionDomain with
    | .error reason => return .error reason
    | .ok proof => pure proof
  let scopedStep ← instantiateNext hfunctionStep hfunctionE
  -- joinsScoped
  let scopedE := mkApp2 (mkConst ``Source.Claim.joinsScoped_of_bodiesScopedCheck) declarationsE
    trueEq
  let typedStep ← Meta.instantiateForall (← instantiateNext scopedStep scopedE)
    #[signature.enc, signature.res, ← signature.result.injective, signature.fn]
  -- typed
  let paramsE := mkApp (mkConst ``Closing.Input.parameters) first
  let typesEq (a : Expr) : MetaM (Expr × Expr) := do
    let arguments := (mkApp signature.enc a).headBeta
    let left ← mkAppM ``List.map #[mkConst ``CertiLean.Runtime.Scalar.impureType, arguments]
    return (arguments, mkApp2 (mkConst ``Eq.refl [1]) (← inferType left) left)
  let typedE ← withLocalDeclD `a signature.inputType fun a => do
    let (arguments, typesE) ← typesEq a
    mkLambdaFVars #[a] (← mkAppOptM ``parametersTyped_of_scalars #[paramsE, arguments, typesE])
  let castedStep ← instantiateNext typedStep typedE
  -- casted
  let .forallE _ castedDomain _ _ := castedStep | return .error "unexpected statement"
  let castedE ← forallBoundedTelescope castedDomain (some 2) fun xs _ => do
    let #[a, memory] := xs | throwError "unexpected statement"
    let (arguments, typesE) ← typesEq a
    mkLambdaFVars xs (mkAppN (mkConst ``Source.Claim.argumentsCasted_of_entryCheck)
      #[first, trueEq, programE, runtimeE, memory, arguments, typesE])
  let readbackStep ← instantiateNext castedStep castedE
  -- readback
  let .forallE _ readbackDomain _ _ := readbackStep | return .error "unexpected statement"
  let .forallE _ _ readbackBody _ := readbackDomain | return .error "unexpected statement"
  let fuel := mkNatLit members.length
  let leaf (goal : Expr) : MetaM Expr := do
    let .app (.app (.const ``Exists [level]) natType) body ← whnfR goal
      | throwError "not an existential: {goal}"
    return mkApp4 (mkConst ``Exists.intro [level]) natType body fuel
      (← reflLeaf (mkApp body fuel).headBeta)
  let scalars := signature.scalars
  let binders := (List.range scalars.size).zip (scalars.toList.map LeanScalar.leanType) |>.map
    fun (i, type) => (Name.mkSimple s!"x{i}", fun _ => pure type)
  let readbackE ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← Core.betaReduce (readbackBody.instantiate1 (← tupleOf ys.toList))
    let caseSplits := (ys.toList.zip scalars.toList).filterMap fun (y, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (y, casesOn, constructors)
    let curried ← mkLambdaFVars ys (← casesProve leaf goal caseSplits)
    withLocalDeclD `a signature.inputType fun a => do
      let parts ← if scalars.isEmpty then pure #[] else Tactic.Header.tupleComponents a scalars.size
      mkLambdaFVars #[a] (mkAppN curried parts)
  let type ← Core.betaReduce (← instantiateNext readbackStep readbackE)
  let value := mkAppN theoremE (head ++ #[runsE, memE, valueE, functionsE,
    closedArgs[closedArgs.size - 2]!, closedArgs[closedArgs.size - 1]!, closedE, functionalE,
    hfunctionE, scopedE, signature.enc, signature.res, ← signature.result.injective, signature.fn,
    typedE, castedE, readbackE])
  match generated? with
  | some (baseE, _, _) =>
    -- no external function: for every `base`, without `GeneratedRuntime.ExcludesOn base`
    return .ok ⟨← mkForallFVars #[baseE] type, ← mkLambdaFVars #[baseE] value,
      signature.scope .generatedRuntime⟩
  | none => return .ok { type, value, scope := signature.scope .dispatcher }
where
  /-- The elaboration of `term` at the type `type`, with no metavariable left. -/
  elabProof (term : Syntax.Term) (type : Expr) : Elab.TermElabM Expr := do
    let proof ← Elab.Term.elabTermEnsuringType term type
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "the proof of {type} has metavariables"
    return proof

/-- The docstring of a statement `f.certified.total` of the module route (`moduleTotalTheorem?`) with
the scope `scope`, in the namespace `ns` of the certificate of `f`, from the module refinement
`refinesName`: a scalar result (`Source.Claim.totalCorrect_of_closedBody`) or a constructor read
from the final memory (`Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars`, or
`Source.Claim.totalCorrect_of_generatedRuntime_image_scalars` in every generated runtime); in the
runtime interface `EndToEnd.dispatcher` only, or in every generated runtime
(`TotalRuntime.generatedRuntime`). -/
def moduleTotalDoc (f ns refinesName : Name) (scope : TotalScope) : String :=
  let program := ns ++ `program
  let constructor := scope.output == .constructor
  let (runtimeText, interface, source, objectTheorem) := match scope.runtime with
    | .generatedRuntime =>
      let bases := if constructor then "every `base` without a transition for a payload \
          external function (`GeneratedRuntime.ExcludesOn base`)" else "every `base`"
      (s!"in the runtime interface `GeneratedRuntime base {program} EndToEnd.dispatcherIds` for \
        {bases} (`EndToEnd.dispatcher {program}` is the one over the empty interface)",
        s!"GeneratedRuntime base {program} EndToEnd.dispatcherIds",
        s!"the refinement of the module route in that runtime interface, from the body \
        validations of the members checked again there \
        (`Concrete.Runtime.BodyProfile.generatedRuntime`, `Closing.moduleCallRefines_linked_at`; \
        `{refinesName}` is the one at `EndToEnd.dispatcher {program}`)",
        "Source.Claim.totalCorrect_of_generatedRuntime_image_scalars")
    | _ => (s!"in the runtime interface `EndToEnd.dispatcher {program}` only",
        s!"EndToEnd.dispatcher {program}", s!"the module refinement `{refinesName}`",
        "Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars")
  if constructor then
    s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over \
      `Source.Claim.clightMemorySystem`, whose outcome is the returned value and the final \
      memory) {runtimeText}: every execution of `clightMemorySystem {program} ({interface}) \
      {ns ++ `function}` from a call on the Clight values of the scalars of the arguments `a` of \
      `{f}` (`Tactic.Certify.LeanScalar.encode`) with a call continuation, from every memory, \
      ends, and every outcome at which it ends holds the image of `{f}` on `a` in its final \
      memory (`Source.Claim.MemRep.image`): a pointer to a constructor block with its tag and \
      fields, or `lean_box(n)`. From {source}, the closure of the C functions of the module \
      (with the functions of `lean.h` with a header row that they call, when they are not \
      closed without them) under calls into themselves, `lean_alloc_ctor`, `lean_ctor_set` and, \
      if they box a `UInt32` or a `Char`, `lean_box_uint32`, and the readback equation of the \
      declaration under the closed calls of the module (`{objectTheorem}`)."
  else
    s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over \
      `Source.Claim.clightSystem`) {runtimeText}: every execution of \
      `clightSystem {program} ({interface}) {ns ++ `function}` from a call on the Clight values \
      of the scalars of the arguments `a` of `{f}` (`Tactic.Certify.LeanScalar.encode`) with a \
      call continuation, from every memory, ends, and every outcome at which it ends is the \
      Clight value of the scalar of `{f}` on `a`. From {source}, the closure of the C functions \
      of the module (with the functions of `lean.h` with a header row that they call, when they \
      are not closed without them) under calls into themselves and the readback equation of the \
      declaration under the closed calls of the module (`Source.Claim.totalCorrect_of_closedBody`)."

/--
The statement, proof and scope (`EndToEnd.dispatcher`, scalar arguments, and a constructor read
from the final memory) of `f.certified.total` through the callee route for `f` with the impure
parameters `parameters`, from the refinement
`refinesE : EndToEnd.CallRefines programE functionE declarationE codeE` of the callee route of the
input `inputE`, when the result type of `f` is an `Option` or a product with an encoding read from
the final memory (`resultEncoding?`); `none` when `f` has no parameter signature
(`parameterSignature?`), a small `Int` parameter (`LeanScalar.intParameter?`) or another result
type (a result type with one value takes `calleeNatTotalTheorem?`), or why there is none (the
reason starts with the kind of the result). The refinement is that of the module route of the one
member `inputE` (`EndToEnd.CallRefines` is `EndToEnd.ModuleCallRefines` at it by definition), and
the statement is that of `moduleObjectTotalTheorem?` with the encoding and depth of
`resultEncoding?` (every outcome holds the image of `f a` in its final memory), whose readback
equation the kernel checks by `Eq.refl`. With `refinesAt?`, which gives for a runtime base
`base` the refinement of the callee route at `GeneratedRuntime base program dispatcherIds`
(`ModuleCallRefinesAt`), the statement is that of `moduleObjectTotalTheorem?` in that runtime
interface for every `base` with `GeneratedRuntime.ExcludesOn base` (the scope
`TotalRuntime.generatedRuntime`).
-/
def calleeTotalTheorem? (f : Name) (parameters : List (Param .impure))
    (programE functionE declarationE codeE inputE refinesE : Expr)
    (refinesAt? : Option (Expr → MetaM Expr) := none) :
    Elab.TermElabM (Except String (Option TotalStatement)) := do
  let .ok signature ← parameterSignature? f parameters | return .ok none
  if (LeanScalar.intParameter? signature.scalars).isSome then return .ok none
  let resultType := signature.resultType
  unless resultType.isAppOf ``Option || resultType.isAppOf ``Prod do return .ok none
  let some (encodingE, depth) := resultEncoding? resultType | return .ok none
  let kind := "a result read from the final memory"
  let membersE ← mkListLit (mkConst ``Closing.Input) [inputE]
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let moduleType := mkAppN (mkConst ``ModuleCallRefines)
    #[programE, declarationsE, functionE, declarationE, codeE]
  let moduleRefinesE ← mkExpectedTypeHint refinesE moduleType
  let module ← match ← ModuleRefinement.of? moduleRefinesE with
    | .error reason => return .error s!"{kind}: {reason}"
    | .ok module => pure module
  let statement ← match refinesAt? with
    | none => moduleObjectTotalTheorem? signature encodingE depth moduleRefinesE module
    | some refinesAt =>
      -- in `GeneratedRuntime base program dispatcherIds` for every `base` with
      -- `GeneratedRuntime.ExcludesOn base`, from the refinement there
      withLocalDeclD `base (mkConst ``CompCert.V318.Concrete.Runtime.Interface) fun baseE =>
        withLocalDeclD `excludes
            (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn) baseE)
            fun excludesE => do
          moduleObjectTotalTheorem? signature encodingE depth moduleRefinesE module
            (some (baseE, excludesE, ← refinesAt baseE))
  match statement with
  | .error reason => return .error s!"{kind}: {reason}"
  | .ok statement =>
    return .ok (some { statement with scope := { statement.scope with output := .constructor } })

/-- The docstring of a statement `f.certified.total` of the callee route (`calleeTotalTheorem?`) with
the scope `scope`, in the namespace `ns` of the certificate of `f`, from the refinement
`refinesName`: a constructor read from the final memory; in the runtime interface
`EndToEnd.dispatcher` only, or in every generated runtime (`TotalRuntime.generatedRuntime`). -/
def calleeTotalDoc (f ns refinesName : Name) (scope : TotalScope) : String :=
  let program := ns ++ `program
  let (runtimeText, interface, source, theoremName) := match scope.runtime with
    | .generatedRuntime =>
      (s!"in the runtime interface `GeneratedRuntime base {program} EndToEnd.dispatcherIds` for \
        every `base` without a transition for a payload external function \
        (`GeneratedRuntime.ExcludesOn base`; `EndToEnd.dispatcher {program}` is the one over \
        the empty interface)", s!"GeneratedRuntime base {program} EndToEnd.dispatcherIds",
        s!"the refinement of the callee route in that runtime interface, from the body \
        validation of `{refinesName}` checked again there \
        (`Concrete.Runtime.BodyProfile.generatedRuntime`, \
        `Closing.Input.CalleeEntryReady.callRefines_linked_at`; `{refinesName}` is the one at \
        `EndToEnd.dispatcher {program}`)",
        "Source.Claim.totalCorrect_of_generatedRuntime_image_scalars")
    | _ => (s!"in the runtime interface `EndToEnd.dispatcher {program}` only",
        s!"EndToEnd.dispatcher {program}", s!"the refinement `{refinesName}`",
        "Source.Claim.totalCorrect_of_moduleCallRefines_image_scalars")
  s!"**Lean source → C correctness** (`Source.Claim.TotalCorrect` over \
    `Source.Claim.clightMemorySystem`, whose outcome is the returned value and the final \
    memory) {runtimeText}: every \
    execution of `clightMemorySystem {program} ({interface}) \
    {ns ++ `function}` from a call on the Clight values of the scalars of the arguments `a` of \
    `{f}` (`Tactic.Certify.LeanScalar.encode`) with a call continuation, from every memory, \
    ends, and every outcome at which it ends holds the image of `{f}` on `a` in its final \
    memory (`Source.Claim.MemRep.image`): a pointer to a constructor block with its tag and \
    fields, or `lean_box(n)`. From {source}, that of the module route of \
    the one declaration of `{f}` (`EndToEnd.CallRefines`, by definition), the closure of its C \
    function, with `lean_box` if it is not closed alone, under calls into themselves, \
    `lean_alloc_ctor`, `lean_ctor_set` and, if it boxes a `UInt32` or a `Char`, \
    `lean_box_uint32`, and the readback equation of the declaration \
    (`{theoremName}`)."

end

end CertiLean.Tactic.Certify
