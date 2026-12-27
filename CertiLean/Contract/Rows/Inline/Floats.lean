/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatCast
public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Contract.Rows.Inline.ToInt

import all Init.Data.Float.Float32
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

/-!
# The claims of the float functions that call a cast or convert the format

* `usize_refines`: `lean_float_to_usize` and `lean_float32_to_usize` test the size of `size_t` and
  call the cast to `uint64_t` or the one to `uint32_t`. On the 64-bit targets they return
  `Float.toUSize` and `Float32.toUSize` of every float, by the header rows of `Float.toUInt64` and
  `Float32.toUInt64` (`Tactic.Header.FloatCast`). The rows have the premise
  `System.Platform.numBits = 64`.
* `isize_refines`: `lean_float_to_isize` and `lean_float32_to_isize` test the size of `size_t` and
  have the text of the cast to `int64_t` in the first branch. On the 64-bit targets they return
  `Float.toISize` and `Float32.toISize` of every float (`isizeCast_toInt`, one proof for the two
  formats from the value as a `double`), with the same premise.
* `convert_refines`: `lean_float_to_float32` and `lean_float32_to_float` return the C conversion of
  their argument. `Float.toFloat32` and `Float32.toFloat` are opaque in Lean, so the source step
  takes the value from CompCert's conversion of the bits (`Format.convert`): the claim says what
  the C function returns and nothing about a Lean definition.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Floats

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (float64Type float32Type signedIntType signedLongType uint64Type
  uint32Type)
open CertiLean.Tactic.Header.FloatOrder
open Float.Model Float.Model.UnpackedFloat
open ObjectBody (straight size t1 t2)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The two float types of Lean. -/
inductive Format
  /-- `Float`, C `double`. -/
  | double
  /-- `Float32`, C `float`. -/
  | single

namespace Format

/-- Both. -/
def all : List Format := [.double, .single]

/-- The C type. -/
def type : Format → CType
  | .double => float64Type
  | .single => float32Type

/-- The bits of a value. -/
abbrev Bits : Format → Type
  | .double => UInt64
  | .single => UInt32

/-- The C value with the bits. -/
def value : (format : Format) → format.Bits → Value
  | .double, bits => .float bits
  | .single, bits => .single bits

/-- The source value with the bits. -/
def scalar : (format : Format) → format.Bits → CertiLean.Runtime.Value
  | .double, bits => .scalar (.floatBits bits)
  | .single, bits => .scalar (.float32Bits bits)

/-- The other format. -/
def other : Format → Format
  | .double => .single
  | .single => .double

/-- The C conversion of a value to the other format: rounding to nearest from `double` to `float`,
exact from `float` to `double`, and quiet on a NaN. -/
def convert : (format : Format) → format.Bits → format.other.Bits
  | .double, bits => Binary64.toSingle bits
  | .single, bits => Binary64.ofSingle bits

/-- The bits of zero. -/
def zero : (format : Format) → format.Bits
  | .double => (0 : UInt64)
  | .single => (0 : UInt32)

/-- The value of a type is the C value with its bits. -/
theorem value_of_scalar {format : Format} {bits : format.Bits} {allocation : BlockAllocation}
    {x : Value} (related : allocation.ValueRelation (format.scalar bits) x) :
    x = format.value bits := by
  obtain ⟨representation, _⟩ := related
  cases format <;> cases representation <;> rfl

theorem scalar_related (format : Format) (bits : format.Bits) (allocation : BlockAllocation) :
    allocation.ValueRelation (format.scalar bits) (format.value bits) := by
  cases format
  · exact ⟨.floatBits _, trivial⟩
  · exact ⟨.float32Bits _, trivial⟩

/-- The casts of a parameter keep its bits. -/
theorem value_casts {program : CheckedProgram} {runtime : Runtime.Interface} (format : Format)
    (bits : format.Bits) (m : Memory.State) :
    (clightModel program runtime).cast (format.value bits) format.type format.type m =
      some (format.value bits) := by
  cases format <;> rfl

theorem type_same (format : Format) :
    Program.declarationTypeBEq format.type format.type = true := by
  cases format <;> decide +kernel

end Format

/-! ## The casts to `size_t` -/

/-- The types that a body may cast to before it converts to `size_t`. -/
inductive Word
  /-- `uint64_t`, where `size_t` has its size. -/
  | uint64
  /-- `uint32_t`, elsewhere. -/
  | uint32

/-- The cast to the type. -/
def Word.target : Word → FloatCastClight.Target
  | .uint64 => .uint64
  | .uint32 => .uint32

/-- The C name of the cast of a format to an unsigned type. -/
def castName : Format → Word → String
  | .double, .uint64 => "lean_float_to_uint64"
  | .double, .uint32 => "lean_float_to_uint32"
  | .single, .uint64 => "lean_float32_to_uint64"
  | .single, .uint32 => "lean_float32_to_uint32"

/-- The cast of a format to an unsigned type. -/
def castFunction (format : Format) (word : Word) : Clight.Function :=
  FloatCastClight.unsignedCast format.type word.target (cName "a") t1

/-- `return (size_t)f(a);`, for the cast `f` to an unsigned type. -/
def returnCast (format : Format) (word : Word) (temporary : Clight.Ident) : Clight.Statement :=
  .sequence (Clight.Statement.makeSeq [.call (some temporary)
      (.variable (cName (castName format word))
        (ClightSemantics.functionType (castFunction format word)))
      [.variable (cName "a") format.type]])
    (.return (some (.cast (.tempVariable temporary word.target.type) size)))

/-- The body of `lean_float_to_usize` and `lean_float32_to_usize`. -/
def usizeFunction (format : Format) : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", format.type)]
  variables := []
  temporaries := [(t2, uint32Type), (t1, uint64Type)]
  body := .ifThenElse
    (.binary .equal (.sizeOf size size) (.sizeOf uint64Type size) signedIntType)
    (returnCast format .uint64 t1) (returnCast format .uint32 t2)

/-- `lean_float_to_usize` and `lean_float32_to_usize`. -/
def usize (format : Format) : Code where
  symbol := match format with
    | .double => "lean_float_to_usize"
    | .single => "lean_float32_to_usize"
  function := usizeFunction format
  callees := [Word.uint64, .uint32].map fun word =>
    (cName (castName format word), .function (.internal (castFunction format word)))

/-- On the 64-bit targets the functions return what the cast to `uint64_t` returns. -/
theorem usize_reads {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {format : Format} {bits : format.Bits} {word : UInt64}
    (within : (usize format).In program)
    (computes : Computes program runtime (castFunction format .uint64) [format.value bits]
      (.long word)) :
    Reads program runtime memory (usizeFunction format) [format.value bits] (.long word) :=
  .of_body (show [cName "a"].Nodup from List.pairwise_singleton _ _) (by cases format <;> rfl) rfl
    ⟨format.value_casts bits, trivial⟩ fun _ =>
    .ifThenElse true
      (.binary (a := .long 8) (b := .long 8) (v := .int 1) (fun _ _ => rfl) (fun _ _ => rfl)
        fun _ => rfl) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.head _), by cases format <;> decide +kernel⟩
      (.cons (.first format.type_same) (format.value_casts bits) .nil) (computes.reads memory) <|
    .next <| .return (.cast (.temporary (ite_eq_left rfl)) fun _ => rfl) fun _ => rfl

/-- On the 64-bit targets the clamped truncation of a float to `size_t` is the one to
`uint64_t`. -/
theorem toUSize_word (numBits : System.Platform.numBits = 64) (u : Float.Model.UnpackedFloat) :
    u.toUSize.toUInt64 = u.toUInt64 := by
  have same : USize.size = UInt64.size := by
    show 2 ^ System.Platform.numBits = 2 ^ 64
    rw [numBits]
  apply UInt64.toNat_inj.mp
  unfold Float.Model.UnpackedFloat.toUSize Float.Model.UnpackedFloat.toUInt64
  rw [USize.toNat_toUInt64, same]
  generalize (Float.Model.UnpackedFloat.toInt 0 _ u).toNat = n
  by_cases below : n < UInt64.size
  · rw [USize.toNat_ofNatClamp_of_lt (same ▸ below), UInt64.toNat_ofNatClamp_of_lt below]
  · have above := Nat.le_of_not_lt below
    rw [USize.toNat_ofNatClamp_of_le (same ▸ above), UInt64.toNat_ofNatClamp_of_le above, same]

/-- The calls of a function from a float type to `size_t`, with the word of the result. -/
def ToUSize {α : Type} (format : Format) (bits : α → format.Bits) (f : α → USize) : Step :=
  fun arguments state finalState result =>
    ∃ a, arguments = [format.scalar (bits a)] ∧ finalState = state ∧
      result = .scalar (.usize (f a).toUInt64)

/-- A C function from a float type to `size_t` implements a function whose word its body returns on
the bits of every float. -/
theorem size_refines {α : Type} {format : Format} {bits : α → format.Bits} {f : α → USize}
    {code : Code} {whole : Step} (within : (ToUSize format bits f).Within whole) (some : α)
    (sound : code.Sound) (dropped : code.dropped = [])
    (types : code.function.parameters.map Prod.snd = [format.type])
    (reads : ∀ {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
      (a : α), code.In program → Reads program runtime memory code.function
        [format.value (bits a)] (.long (f a).toUInt64)) :
    Refines (.of whole (ToUSize format bits f) within) Untied code :=
  refines_of_reads untied_keeps (fun ⟨_, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - - _ state _ _ ⟨a, rfl, rfl, rfl⟩ reserved
        allocation memory values relation - related
      rw [dropped] at related
      cases related with
      | cons head rest =>
        cases rest
        cases Format.value_of_scalar head
        exact ⟨_, reads a within, .usize _, trivial⟩)
    sound.foreign
    (Sample.covers sound.names sound.placed Sample.untied
      ⟨[format.scalar (bits some)], _, _, ⟨some, rfl, rfl, rfl⟩, by
        unfold Sample.Passed
        rw [dropped, types]
        exact ⟨by cases format <;> rfl, fun _ _ => by cases format <;> exact .cons rfl .nil⟩⟩)

/-- **`lean_float_to_usize` and `lean_float32_to_usize` implement a function whose value is the
word that the cast to `uint64_t` computes.** -/
theorem usize_refines {α : Type} (format : Format) (bits : α → format.Bits) (f : α → USize)
    {whole : Step} (within : (ToUSize format bits f).Within whole) (some : α)
    (computes : ∀ {program : CheckedProgram} {runtime : Runtime.Interface} (a : α),
      Computes program runtime (castFunction format .uint64) [format.value (bits a)]
        (.long (f a).toUInt64)) :
    Refines (.of whole (ToUSize format bits f) within) Untied (usize format) :=
  size_refines within some
    { names := by cases format <;> decide +kernel
      placed := by cases format <;> decide +kernel
      foreign := by simp [usize] } rfl rfl
    fun a within => usize_reads within (computes a)

/-- The calls of `ToUSize` are calls of every function with that word as its result, when the bits
of a float stand for it. -/
theorem ToUSize.within {α β : Type} [Represents α] [Inline.Word β] {format : Format}
    {bits : α → format.Bits} (f : α → β) {g : α → USize}
    (is : ∀ state a, Represents.Is state a (format.scalar (bits a)))
    (same : ∀ a, Inline.Word.source (f a) = .scalar (.usize (g a).toUInt64)) :
    (ToUSize format bits g).Within (.calls f) := by
  rintro _ state _ _ - ⟨a, rfl, -, rfl⟩
  exact ⟨a, _, _, rfl, is state a, rfl, (same a).symm⟩

/-- The bits of a `Float` stand for it. -/
theorem double_is (state : CertiLean.Runtime.State) (a : Float) :
    Represents.Is state a (Format.double.scalar a.toBits) :=
  ⟨_, rfl, LeanFloat.ofBits_toBits a⟩

/-- The bits of a `Float32` stand for it. -/
theorem single_is (state : CertiLean.Runtime.State) (a : Float32) :
    Represents.Is state a (Format.single.scalar a.toBits) :=
  ⟨_, rfl, LeanFloat32.ofBits_toBits a⟩

inline_rows f in [Float.toUSize] := fun numBits : System.Platform.numBits = 64 =>
  usize_refines .double Float.toBits f (ToUSize.within f double_is fun _ => rfl) 0 fun a => by
    have same : (Float.toUSize a).toUInt64 = Float.toUInt64 a := toUSize_word numBits _
    exact same ▸ Header.Float.computes_toUInt64 a

inline_rows f in [Float32.toUSize] := fun numBits : System.Platform.numBits = 64 =>
  usize_refines .single Float32.toBits f (ToUSize.within f single_is fun _ => rfl) 0 fun a => by
    have same : (Float32.toUSize a).toUInt64 = Float32.toUInt64 a := toUSize_word numBits _
    exact same ▸ Header.Float32.computes_toUInt64 a

/-! ## The casts to `size_t` through `ptrdiff_t` -/

/-- The cast of a branch to `ptrdiff_t`, which is `long` on the LP64 targets: with the bounds of
`int64_t` where `size_t` has the size of `uint64_t`, and with those of `int32_t` elsewhere. -/
def Word.signedTarget : Word → FloatCastClight.SignedTarget
  | .uint64 => .int64
  | .uint32 => { FloatCastClight.SignedTarget.int32 with
      type := signedLongType
      returnType := size
      conditionalType := signedLongType }

/-- The body of a branch, with its variable `result` and its temporary. -/
def castBranch (format : Format) (word : Word) (first result temporary : Clight.Ident) :
    Clight.Statement :=
  (FloatCastClight.signedCast format.type word.signedTarget first result temporary).body

/-- The body of `lean_float_to_isize` (lean.h:3433-3445)
```c
static inline size_t lean_float_to_isize(double a) {
    if (sizeof(size_t) == sizeof(uint64_t)) {
        ptrdiff_t result;
        if (lean_float_isnan(a)) result = 0;
        else result = -9223372036854775809. < a ? (a < 9223372036854775808. ? (ptrdiff_t)a : INT64_MAX) : INT64_MIN;
        return (size_t)result;
    } else {
        ptrdiff_t result;
        if (lean_float_isnan(a)) result = 0;
        else result = -2147483649. < a ? (a < 2147483648. ? (ptrdiff_t)a : INT32_MAX) : INT32_MIN;
        return (size_t)result;
    }
}
```
and of `lean_float32_to_isize` (lean.h:3594), at any names. Each branch has a variable `result`; a
Clight function gives them two names. -/
def isizeCast (format : Format) (first result result' temporary temporary' : Clight.Ident) :
    Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, format.type)]
  variables := [(result, signedLongType), (result', signedLongType)]
  temporaries := [(temporary', signedLongType), (temporary, signedLongType)]
  body := .ifThenElse
    (.binary .equal (.sizeOf size size) (.sizeOf uint64Type size) signedIntType)
    (castBranch format .uint64 first result temporary)
    (castBranch format .uint32 first result' temporary')

/-- A value as a `double`, with which the bounds are compared. -/
def Format.wide : (format : Format) → format.Bits → UInt64
  | .double, bits => bits
  | .single, bits => Binary64.ofSingle bits

/-- What the first branch stores in `result`, for a value that is `wide` as a `double`. -/
def castLong (wide : UInt64) : Option UInt64 :=
  if FloatFormat.notEqual wide wide then some 0 else
  if FloatFormat.less (FloatFormat.neg 0x43E0000000000000) wide then
    if FloatFormat.less wide 0x43E0000000000000 then FloatFormat.toWord UInt64 .signed wide
    else some 9223372036854775807
  else some 9223372036854775808

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {first result result' temporary temporary' : Clight.Ident}

/-- The first branch returns what it stores in `result`. -/
theorem isizeCast_computes {format : Format} {bits : format.Bits} {word : UInt64}
    (nodup : [first, result, result'].Nodup) (value : castLong (format.wide bits) = some word) :
    Computes program runtime (isizeCast format first result result' temporary temporary')
      [format.value bits] (.long word) := by
  refine computes_of_callsReturn nodup (byValueType_of_all (by cases format <;> rfl)) rfl
    ⟨by cases format
        · exact castedValue_float64 _
        · exact castedValue_float32 _, trivial⟩ fun temps =>
    .ifThenElse (u := .int 1) (decision := true) (fun _ => rfl) (fun _ => rfl) ?_
  generalize reader : parameterValue? _ _ = var
  have read : var first format.type = some (format.value bits) := by
    rw [← reader]
    cases format <;> simp [parameterValue?, Format.type, isizeCast] <;> rfl
  have returned (temps) (w : UInt64) (value : Clight.Expr) (u : Value)
      (evaluates : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value =
        some u)
      (casts : ∀ memory, (clightModel program runtime).cast u value.typeOf signedLongType memory =
        some (.long w)) :
      CallsReturn program runtime
        (isizeCast format first result result' temporary temporary') var
        (.assign (.variable result signedLongType) value)
        [.sequence .skip (.return (some (.cast (.variable result signedLongType) uint64Type)))]
        temps (.long w) :=
    .assign (List.mem_cons_of_mem _ (.head _)) rfl evaluates casts <| .next <| .sequence <|
      .next <| .tail fun _ => by simp [execStmt?, evalExpr?, setVariable]; rfl
  have number (temps) (memory : Memory.State) :
      evalExpr? (clightModel program runtime) var temps memory
        (.binary .notEqual (.variable first format.type) (.variable first format.type)
          UIntHeaderClight.intType) =
        some (Scalar.valueOfBool
          (FloatFormat.notEqual (format.wide bits) (format.wide bits))) := by
    simp only [evalExpr?, read]
    cases format
    · rfl
    · exact congrArg (fun b => some (Scalar.valueOfBool b))
        (FloatSingle.notEqual_ofSingle bits).symm
  have low (temps) (memory : Memory.State) :
      evalExpr? (clightModel program runtime) var temps memory
        (.binary .less (.unary .neg (.constFloat 0x43E0000000000000 float64Type) float64Type)
          (.variable first format.type) UIntHeaderClight.intType) =
        some (Scalar.valueOfBool
          (FloatFormat.less (FloatFormat.neg 0x43E0000000000000) (format.wide bits))) := by
    simp only [evalExpr?, read]
    cases format <;> rfl
  have high (temps) (memory : Memory.State) :
      evalExpr? (clightModel program runtime) var temps memory
        (.binary .less (.variable first format.type) (.constFloat 0x43E0000000000000 float64Type)
          UIntHeaderClight.intType) =
        some (Scalar.valueOfBool
          (FloatFormat.less (format.wide bits) 0x43E0000000000000)) := by
    simp only [evalExpr?, read]
    cases format <;> rfl
  have whole {word : UInt64}
      (fits : FloatFormat.toWord UInt64 .signed (format.wide bits) = some word) (temps)
      (memory : Memory.State) :
      evalExpr? (clightModel program runtime) var temps memory
        (.cast (.variable first format.type) signedLongType) = some (.long word) := by
    simp only [evalExpr?, read]
    cases format
    · exact congrArg (Option.map Value.long) fits
    · refine (congrArg (Option.map Value.long) (?_ : _ = _)).trans
        (congrArg (Option.map Value.long) fits)
      exact congrArg (Option.map FixedWord.repr)
        (FloatSingle.floatToIntInRange_ofSingle _ _ bits).symm
  have decided (b : Bool) (memory : Memory.State) : (clightModel program runtime).boolValue
      (Scalar.valueOfBool b) UIntHeaderClight.intType memory = some b := by cases b <;> rfl
  have held (temps : TempEnvironment (clightModel program runtime)) (u : Value)
      (memory : Memory.State) : evalExpr? (clightModel program runtime) var
        (temps.set temporary u) memory (.tempVariable temporary signedLongType) = some u :=
    ite_eq_left rfl
  have stored (w : UInt64) (value : Clight.Expr) (u : Value) (temps)
      (evaluates : ∀ memory, evalExpr? (clightModel program runtime) var temps memory value =
        some u)
      (casts : ∀ memory, (clightModel program runtime).cast u value.typeOf signedLongType memory =
        some (.long w)) :
      CallsReturn program runtime
        (isizeCast format first result result' temporary temporary') var
        (.sequence (.sequence .skip (.setTemp temporary (.cast value signedLongType)))
          (.setTemp temporary (.cast (.tempVariable temporary signedLongType) signedLongType)))
        [.assign (.variable result signedLongType) (.tempVariable temporary signedLongType),
          .sequence .skip (.return (some (.cast (.variable result signedLongType) uint64Type)))]
        temps (.long w) :=
    .sequence <| .sequence <| .next <|
    .setTemp (u := .long w) (fun _ => by rw [evalExpr?, evaluates]; exact casts _) <| .next <|
    .setTemp (u := .long w) (fun memory => (congrArg (Option.bind · fun v =>
      (clightModel program runtime).cast v signedLongType signedLongType memory)
        (held temps (.long w) memory)).trans rfl) <| .next <|
    returned _ w _ (.long w) (held _ _) fun _ => rfl
  unfold castLong at value
  refine .sequence <| .sequence <| .next <| .ifThenElse (number _) (decided _) ?_
  cases nan : FloatFormat.notEqual (format.wide bits) (format.wide bits) <;>
    simp only [nan, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at value ⊢
  · refine .sequence <| .sequence <| .next <| .ifThenElse (low _) (decided _) ?_
    cases above : FloatFormat.less (FloatFormat.neg 0x43E0000000000000) (format.wide bits) <;>
      simp only [above, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at value ⊢
    · subst value
      exact .sequence <| .next <| .setTemp (u := .long 9223372036854775808) (fun _ => rfl) <|
        .next <| returned _ _ _ _ (held _ _) fun _ => rfl
    · refine .sequence <| .next <| .ifThenElse (high _) (decided _) ?_
      cases below : FloatFormat.less (format.wide bits) 0x43E0000000000000 <;>
        simp only [below, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at value ⊢
      · subst value
        exact stored _ _ (.long 9223372036854775807) _ (fun _ => rfl) fun _ => rfl
      · exact stored _ _ _ _ (whole value _) fun _ => rfl
  · subst value
    exact .sequence <| .next <| returned _ _ _ (.int 0) (fun _ => rfl) fun _ => rfl

/-- The word of an integer in the range of `Int64`. -/
theorem repr_clamp {i : Int} (low : 1 - 9223372036854775808 ≤ i) (high : i < 9223372036854775808) :
    (FixedWord.repr i : UInt64) = (Int64.ofIntClamp i).toUInt64 := by
  rw [← Int64.ofIntLE_eq_ofIntClamp (h₁ := by rw [FloatCast.Int64.minValue_toInt]; omega)
    (h₂ := by rw [FloatCast.Int64.maxValue_toInt]; omega), Int64.ofIntLE_eq_ofInt]
  rfl

/-- **The first branch returns the truncation of the float, clamped to the range of `Int64`.** -/
theorem isizeCast_toInt (format : Format) (nodup : [first, result, result'].Nodup)
    (bits : format.Bits) :
    Computes program runtime (isizeCast format first result result' temporary temporary')
      [format.value bits] (.long (Int64.ofIntClamp ((Binary64.model (format.wide bits)).unpack.toInt
        (-9223372036854775808) 9223372036854775807)).toUInt64) :=
  FloatCast.computes_cast_of (W := format.Bits) format.value format.wide
    (res := fun n => .long (Int64.ofIntClamp n).toUInt64) (Nh := 9223372036854775808)
    (lo := 1 - 9223372036854775808) (Lr := -(2 ^ 63)) (Hr := 2 ^ 63 - 1)
    (FloatFormat.less (FloatFormat.neg 0x43E0000000000000))
    (UnpackedFloat.finite .negative (2 ^ 52) 11 (by decide)).lt
    (fun _ => by
      simp only [FloatFormat.less, FloatModel.lt, FloatFormat.model]
      rw [Float.Model.lt, FloatCast.Int64.low_unpack] <;> rfl)
    FloatCast.Int64.high_unpack
    (fun _ h h' => toInt_le FloatCast.Int64.low_canonical FloatCast.Int64.low_scaled (by decide)
      h h')
    (fun _ h h' => le_toInt_signed (L := -9223372036854775808) FloatCast.Int64.high_canonical
      FloatCast.Int64.high_scaled (by decide) h h')
    (fun _ h h' => floatToIntInRange_signed FloatCast.Int64.low_canonical
      FloatCast.Int64.low_scaled FloatCast.Int64.high_canonical FloatCast.Int64.high_scaled h h'
      (by decide) (by decide))
    (fun i h => congrArg (fun n => Value.long n.toUInt64) (FloatCast.Int64.ofIntClamp_min i h))
    (fun i h => congrArg (fun n => Value.long n.toUInt64) (FloatCast.Int64.ofIntClamp_max i h))
    (fun _ nan => isizeCast_computes nodup (by rw [castLong, nan]; rfl))
    (fun _ nan low => isizeCast_computes nodup (by rw [castLong, nan, low]; rfl))
    (fun _ nan low high => isizeCast_computes nodup (by rw [castLong, nan, low, high]; rfl))
    (fun _ i nan low high range least below => isizeCast_computes nodup (by
      rw [castLong, nan, low, high, ← repr_clamp least below]
      exact congrArg (Option.map FixedWord.repr) range))
    bits

end

/-- On the 64-bit targets the truncation of a float clamped to `ISize` is the one clamped to
`Int64`. -/
theorem toISize_word (numBits : System.Platform.numBits = 64) (u : UnpackedFloat) :
    u.toISize.toUSize.toUInt64 =
      (Int64.ofIntClamp (u.toInt (-9223372036854775808) 9223372036854775807)).toUInt64 := by
  have least : ISize.minValue.toInt = -9223372036854775808 := by
    rw [ISize.toInt_minValue, numBits]; rfl
  have most : ISize.maxValue.toInt = 9223372036854775807 := by
    rw [ISize.toInt_maxValue, numBits]; rfl
  unfold UnpackedFloat.toISize
  rw [least, most]
  generalize u.toInt (-9223372036854775808) 9223372036854775807 = n
  have same : (ISize.ofIntClamp n).toInt = (Int64.ofIntClamp n).toInt := by
    have least' := FloatCast.Int64.minValue_toInt
    have most' := FloatCast.Int64.maxValue_toInt
    by_cases low : -9223372036854775808 ≤ n
    · by_cases high : n ≤ 9223372036854775807
      · rw [ISize.toInt_ofIntClamp (least ▸ low) (most ▸ high),
          Int64.toInt_ofIntClamp (least' ▸ low) (most' ▸ high)]
      · rw [ISize.ofIntClamp, Int64.ofIntClamp, dite_eq_left (least ▸ low),
          dite_eq_right (most ▸ high), dite_eq_left (least' ▸ low), dite_eq_right (most' ▸ high),
          most, most']
    · rw [ISize.ofIntClamp, Int64.ofIntClamp, dite_eq_right (least ▸ low),
        dite_eq_right (least' ▸ low), least, least']
  rw [ToInt.isize_toInt numBits] at same
  exact UInt64.toBitVec_inj.mp (BitVec.toInt_inj.mp same)

/-- `lean_float_to_isize` and `lean_float32_to_isize`. -/
def isize (format : Format) : Code where
  symbol := match format with
    | .double => "lean_float_to_isize"
    | .single => "lean_float32_to_isize"
  function := isizeCast format (cName "a") (cName "result") (cName "result__1") t1 t2
  callees := []

/-- **`lean_float_to_isize` and `lean_float32_to_isize` implement a function whose value is the
truncation of the float, clamped to the range of a 64-bit word.** -/
theorem isize_refines {α : Type} (format : Format) (bits : α → format.Bits) (f : α → ISize)
    {whole : Step} (within : (ToUSize format bits fun a => (f a).toUSize).Within whole) (some : α)
    (value : ∀ a, (f a).toUSize.toUInt64 = (Int64.ofIntClamp
      ((Binary64.model (format.wide (bits a))).unpack.toInt (-9223372036854775808)
        9223372036854775807)).toUInt64) :
    Refines (.of whole (ToUSize format bits fun a => (f a).toUSize) within) Untied (isize format) :=
  size_refines within some
    { names := by cases format <;> decide +kernel
      placed := by cases format <;> decide +kernel
      foreign := by simp [isize] } rfl rfl
    fun a _ => by
      rw [value]
      exact (isizeCast_toInt format (by decide +kernel) (bits a)).reads _

inline_rows f in [Float.toISize] := fun numBits : System.Platform.numBits = 64 =>
  isize_refines .double Float.toBits f (ToUSize.within f double_is fun _ => rfl) 0 fun a => by
    show _ = (Int64.ofIntClamp ((Binary64.model a.toBits).unpack.toInt _ _)).toUInt64
    rw [show Binary64.model a.toBits = a.toModel from LeanFloat.model_ofBits_toBits _]
    exact toISize_word numBits _

inline_rows f in [Float32.toISize] := fun numBits : System.Platform.numBits = 64 =>
  isize_refines .single Float32.toBits f (ToUSize.within f single_is fun _ => rfl) 0 fun a => by
    show _ = (Int64.ofIntClamp
      ((Binary64.model (Binary64.ofSingle a.toBits)).unpack.toInt _ _)).toUInt64
    rw [FloatSingle.toInt_ofSingle,
      show Binary32.model a.toBits = a.toModel from LeanFloat32.model_ofBits_toBits _]
    exact toISize_word numBits _

/-! ## The conversions between the formats -/

/-- The extern that converts a format to the other. -/
def convertName : Format → Lean.Name
  | .double => ``Float.toFloat32
  | .single => ``Float32.toFloat

/-- `lean_float_to_float32` and `lean_float32_to_float`: `return (type)a;`. -/
def convert (format : Format) : Code where
  symbol := match format with
    | .double => "lean_float_to_float32"
    | .single => "lean_float32_to_float"
  function := straight format.other.type [(cName "a", format.type)] []
    (.cast (.variable (cName "a") format.type) format.other.type)

/-- The calls of a conversion: any float, with the value of the C conversion. -/
def Convert (format : Format) : Step := fun arguments state finalState result =>
  ∃ bits, arguments = [format.scalar bits] ∧ finalState = state ∧
    result = format.other.scalar (format.convert bits)

/-- **The conversions between `double` and `float` return the C conversion of their argument.** -/
@[inline_family Format.all convertName]
theorem convert_refines (format : Format) :
    Refines (.given (convertName format) (Convert format)) Untied (convert format) :=
  refines_of_reads untied_keeps (fun ⟨_, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within - - _ state _ _ ⟨bits, rfl, rfl, rfl⟩ reserved
        allocation memory values relation - related
      cases related with
      | cons head rest =>
        cases rest
        cases Format.value_of_scalar head
        refine ⟨format.other.value (format.convert bits), ?_,
          format.other.scalar_related _ allocation⟩
        exact .of_body (show [cName "a"].Nodup from List.pairwise_singleton _ _)
          (by cases format <;> rfl) rfl ⟨format.value_casts bits, trivial⟩ fun _ =>
          .sequence <| .next <|
          .return (.cast (.first format.type_same) fun _ => by cases format <;> rfl)
            (format.other.value_casts _))
    (by simp [convert])
    (Sample.covers (by cases format <;> decide +kernel) (by cases format <;> decide +kernel)
      Sample.untied ⟨[format.scalar format.zero], _, _, ⟨format.zero, rfl, rfl, rfl⟩,
        by cases format <;> passes⟩)

end CertiLean.Tactic.Header.Inline.Floats
