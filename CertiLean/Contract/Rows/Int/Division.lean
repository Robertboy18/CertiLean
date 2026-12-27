/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntArith
public import CertiLean.Contract.Rows.Int.Mod
public import CertiLean.Runtime.Header.Inline.CallSiteReach
public import CertiLean.Runtime.Header.Inline.IntDivDefinitions

/-!
# The four `Int` division functions of lean.h on small `Int`s

The 64-bit fast paths of `lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod`
(lean.h:2028-2173, Lean 4.37.0, behind the externs `Int.tdiv`, `Int.tmod`, `Int.ediv` and
`Int.emod`; `IntArithClight.Division`) on two scalar objects read both arguments as `int64_t`,
return `lean_box(0)` (the quotients) or `a1` (the remainders) on a zero divisor, and otherwise
`lean_int64_to_int` of the C quotient or remainder, corrected towards the Euclidean result for
`ediv` and `emod`.

The word arithmetic, for all small values (`Source.Model.IntSmall`):

* `div?_ofNat_tdiv`: the C quotient `v1 / v2` (CompCert `divs`, `FixedWord.div?` at `.signed`) of the
  `int64_t` words of a small `a` and a small `b ≠ 0` is defined (`v2` is not `0`, `v1` is not
  `INT64_MIN`) and is the word of `Int.tdiv a b`;
* `edivCorrection_word`: the correction `r < 0 ? (d > 0 ? q - 1 : q + 1) : q` of `lean_int_ediv`
  on the words of `Int.tdiv a b` and `Int.tmod a b` is the word of `a / b`
  (`Runtime.Contract.IntArith.ediv_value`);
* `apply_small_of_remainder`: the remainders of small `Int`s are small.
* `apply_small_or_overflow`: the four operations on small `Int`s give a small `Int`, but for the
  quotients of `-2 ^ 31` by `-1`.

The header row, `computes_intDivision_small`: for each of the four operations `op`, the Clight1 body
`IntArithClight.Division.function op` (`Runtime.Header.Inline.IntDivDefinitions`) has an execution
returning, on the scalar objects of every small `a` and every small `b`, `b = 0` included, the
scalar object of `op.contract.apply a b` (`Division.contract`) whenever that is small, in every
program that provides the callees it reaches on LP64 (`Computes`: for every initial memory there
exists a final memory preserving its existing blocks such that, for every continuation, some finite
execution returns the stated value to `continuation.callContinuation` in that final memory; it says
nothing about the other executions). The only small arguments with a result that is not small are `a
= -2 ^ 31` and `b = -1` for the quotients, where `lean_int64_to_int` calls `lean_big_int64_to_int`.
Both runs share `reach_intDivision`, the run up to the last statement, at the judgment
`Runtime.Header.Inline.CallsReach`; the row is its corollary. The runs under the contracts of
`Contract.IntArith`, that call and heap arguments included, are in
`Contract.Rows.Int.DivisionBig`.

The row is a statement about these four Clight1 functions. No dispatcher node calls them and
`ToClight.intArithDefinitions` does not lower them, so no generated program reaches them.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (IntSmall)
open CertiLean.EmitC.IntArithClight (Division)

/-- The signed value of the `int64_t` word of an `i` between `-2 ^ 63` and `2 ^ 63` is `i`. -/
private theorem toInt_ofNat_emod_of_bounds {i : Int} (lower : -2 ^ 63 ≤ i) (upper : i < 2 ^ 63) :
    (UInt64.ofNat (i % 2 ^ 64).toNat).toBitVec.toInt = i := by
  rw [toBitVec_ofNat_emod, BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> omega

/-- **The quotient of `lean_int_div` on small `Int`s.** The C quotient `v1 / v2` of two `int64_t`
(`FixedWord.div?` at `.signed`, CompCert `divs`) of the words of a small `a` and a small `b ≠ 0` is
defined and is the word of `Int.tdiv a b`, `2 ^ 31` at `a = -2 ^ 31` and `b = -1` included. -/
theorem div?_ofNat_tdiv {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    FixedWord.div? .signed (UInt64.ofNat (a % 2 ^ 64).toNat) (UInt64.ofNat (b % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat) := by
  have first := toInt_ofNat_emod firstSmall
  have second := toInt_ofNat_emod secondSmall
  have bound := Int.natAbs_tdiv_le_natAbs a b
  have notZero : (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec ≠ FixedWidth.zero 64 := by
    intro equal
    have zero : (FixedWidth.zero 64).toInt = 0 := by decide
    rw [equal, zero] at second
    exact nonzero second.symm
  have notMinimum : (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec ≠ BitVec.intMin 64 := by
    intro equal
    have minimum : (BitVec.intMin 64).toInt = -2 ^ 63 := by decide
    rw [equal, minimum] at first
    unfold IntSmall at firstSmall
    omega
  have minimum : FixedWidth.repr 64 (FixedWidth.minSigned 64) = BitVec.intMin 64 := by decide
  have defined : FixedWidth.signedDiv? (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec
      (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec =
        some ((UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec.sdiv
          (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec) := by
    unfold FixedWidth.signedDiv?
    rw [ite_eq_right notZero, ite_eq_right (fun both => notMinimum (both.1.trans minimum))]
    rfl
  unfold FixedWord.div? FixedWidth.div?
  dsimp only [FixedWord.toBits]
  rw [defined]
  show some (Word64.ofBits _) = _
  congr 1
  apply UInt64.toBitVec_inj.mp
  apply BitVec.toInt_inj.mp
  show (BitVec.sdiv _ _).toInt = _
  unfold IntSmall at firstSmall
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inl notMinimum), first, second,
    toInt_ofNat_emod_of_bounds (by omega) (by omega)]

/-- **The correction of `lean_int_ediv` on small `Int`s**, at the words of the model
(`FixedWord.signedLess`, `FixedWord.sub` and `FixedWord.add`, the `int` constant `1` converted to
`int64_t`): on a word `r` whose signed value is `Int.tmod a b`,
`r < 0 ? (d > 0 ? q - 1 : q + 1) : q` at the word `q` of `Int.tdiv a b` is the word of `a / b`, for
every `a` and every small `b ≠ 0`. -/
theorem edivCorrection_word {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0)
    {r : UInt64} (remainder : r.toBitVec.toInt = a.tmod b) :
    (if FixedWord.signedLess r Word64.zero then
      (if FixedWord.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) then
        FixedWord.sub (UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat)
          (Word32.toLong .signed (UInt32.ofNat 1))
       else FixedWord.add (UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat)
          (Word32.toLong .signed (UInt32.ofNat 1)))
     else UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat) = UInt64.ofNat ((a / b) % 2 ^ 64).toNat := by
  have second := toInt_ofNat_emod secondSmall
  have zero : (Word64.zero).toBitVec.toInt = 0 := by decide
  have rLess : FixedWord.signedLess r Word64.zero = decide (a.tmod b < 0) := by
    unfold FixedWord.signedLess FixedWidth.signedLess
    dsimp only [FixedWord.toBits]
    rw [BitVec.slt_eq_decide, zero, remainder]
  have bLess : FixedWord.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) =
      decide (0 < b) := by
    unfold FixedWord.signedLess FixedWidth.signedLess
    dsimp only [FixedWord.toBits]
    rw [BitVec.slt_eq_decide, zero, second]
  have one : Word32.toLong .signed (UInt32.ofNat 1) = UInt64.ofNat ((1 : Int) % 2 ^ 64).toNat := by
    decide
  have sub := word_ofNat_emod .sub (a.tdiv b) 1
  have add := word_ofNat_emod .add (a.tdiv b) 1
  rw [rLess, bLess, one, ← Runtime.Contract.IntArith.ediv_value a nonzero]
  by_cases negative : a.tmod b < 0
  · simp only [negative, decide_true, ite_true]
    by_cases positive : 0 < b
    · simp only [positive, decide_true, ite_true]
      exact sub
    · simp only [positive, decide_false, Bool.false_eq_true, ite_false]
      exact add
  · simp only [negative, decide_false, Bool.false_eq_true, ite_false]

/-- The operation of the contract family `Contract.IntArith` that a division function
implements: `Contract.IntArith.apply` at it is the Lean meaning of the function (`a.tdiv b`,
`a.tmod b`, `a / b` and `a % b`), and `Contract.IntArith.symbol` at it is its slow path
`Division.bigName`. -/
def _root_.CertiLean.EmitC.IntArithClight.Division.contract :
    Division → Runtime.Contract.IntArith
  | .tdiv => .tdiv
  | .tmod => .tmod
  | .ediv => .ediv
  | .emod => .emod

/-- The remainders (`Division.tmod` and `Division.emod`) of a small `a` by a small `b` are small,
`b = 0` included. -/
theorem apply_small_of_remainder {op : Division} (remainder : op.quotient = false) {a b : Int}
    (firstSmall : IntSmall a) (secondSmall : IntSmall b) : IntSmall (op.contract.apply a b) := by
  by_cases zero : b = 0
  · subst zero
    cases op <;> simp_all [Division.quotient, Division.contract, Runtime.Contract.IntArith.apply]
  · cases op
    · exact absurd remainder (by decide)
    · exact tmod_small secondSmall zero
    · exact absurd remainder (by decide)
    · exact emod_small secondSmall zero

/-- **The one overflow of the four operations on small `Int`s.** The result of `op` on a small `a`
and a small `b`, `b = 0` included, is small, except for the quotients (`Division.tdiv` and
`Division.ediv`) of `-2 ^ 31` by `-1`, which are `2 ^ 31`: `|a.tdiv b|` is `|a| / |b|`, at most
`2 ^ 30` when `|b| ≥ 2`, and `a / b` is `a.tdiv b` or one away from it
(`Runtime.Contract.IntArith.ediv_value`). -/
theorem apply_small_or_overflow (op : Division) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) :
    IntSmall (op.contract.apply a b) ∨ (op.quotient = true ∧ a = -2 ^ 31 ∧ b = -1) := by
  cases quotient : op.quotient
  · exact .inl (apply_small_of_remainder quotient firstSmall secondSmall)
  by_cases overflow : a = -2 ^ 31 ∧ b = -1
  · exact .inr ⟨rfl, overflow⟩
  refine .inl ?_
  unfold IntSmall at firstSmall secondSmall
  have half : b = 1 ∨ b = -1 ∨ 2 * (a.tdiv b).natAbs ≤ a.natAbs := by
    have abs : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
    by_cases two : 2 ≤ b.natAbs
    · have le : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left two (by decide)
      omega
    · by_cases zero : b.natAbs = 0
      · rw [zero, Nat.div_zero] at abs
        omega
      · omega
  cases op
  · show IntSmall (a.tdiv b)
    unfold IntSmall
    rcases half with rfl | rfl | half
    · rw [Int.tdiv_one]
      omega
    · rw [Int.tdiv_neg, Int.tdiv_one]
      omega
    · omega
  · exact absurd quotient (by decide)
  · show IntSmall (a / b)
    by_cases zero : b = 0
    · rw [zero, Int.ediv_zero]
      unfold IntSmall
      omega
    rw [← Runtime.Contract.IntArith.ediv_value a zero]
    unfold IntSmall
    rcases half with rfl | rfl | half
    · simp only [Int.tmod_one, Int.tdiv_one]
      omega
    · simp only [Int.tmod_neg, Int.tmod_one, Int.tdiv_neg, Int.tdiv_one]
      split <;> omega
    · split
      · split <;> omega
      · omega
  · exact absurd quotient (by decide)

/-! ## The header rows of `Int.tdiv`, `Int.tmod`, `Int.ediv` and `Int.emod` -/

section Row

open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers DivisionIdentifiers clight1Int64ToIntFunction)
open CertiLean.Source.Model (intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {headerIds : InlineHeaderClight.Identifiers}

/-- The read of a small `i` by the reader of `op` (`lean_scalar_to_int` at `int` for the quotients,
`lean_scalar_to_int64` at `int64_t` for the remainders) returns a value whose conversion to
`int64_t` is the word of `i`. -/
private theorem computes_read (op : Division)
    {scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    {i : Int} (small : IntSmall i) :
    ∃ u, Computes program runtime
        (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
          scalarArgument scalarTemporary op.readType) [.long (taggedWord (intPayload i))] u ∧
      ∀ memory, (clightModel program runtime).cast u op.readType ScalarClight.signedLongType
        memory = some (.long (UInt64.ofNat (i % 2 ^ 64).toNat)) := by
  rw [← Contract.OfNat.scalarToInt64_taggedWord small]
  cases op
  · exact ⟨_, NatCompare.computes_scalarToIntAt_of_unboxCall unboxCall _
      (result := .int (Word64.lowWord (taggedWord (intPayload i) >>> 1))) (fun _ => rfl),
      fun _ => rfl⟩
  · exact ⟨_, computes_scalarToInt64_of_unboxCall unboxCall _, fun _ => rfl⟩
  · exact ⟨_, NatCompare.computes_scalarToIntAt_of_unboxCall unboxCall _
      (result := .int (Word64.lowWord (taggedWord (intPayload i) >>> 1))) (fun _ => rfl),
      fun _ => rfl⟩
  · exact ⟨_, computes_scalarToInt64_of_unboxCall unboxCall _, fun _ => rfl⟩

/-- `return lean_box(0);` (`IntArithClight.returnCall`, the result in `result`) in a division
function whose `lean_box` at `ids.box` is the Clight1 `lean_box` of LP64 returns the scalar object
`taggedWord n` of the converted `int` constant `0`. -/
private theorem callsReturn_boxZero {pointer : Clight.CType} {op : Division} {ids : Identifiers}
    {d : DivisionIdentifiers} {big result : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (target : CallTarget program (op.function pointer ids d big) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      pointer)
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {pending : List Clight.Statement} {temps : TempEnvironment (clightModel program runtime)}
    {n : Nat} (zero : (Word32.toLong .signed (UInt32.ofNat 0)).toNat = n) :
    CallsReturn program runtime (op.function pointer ids d big) var
      (IntArithClight.returnCall pointer result
        (.variable ids.box (NatToIntClight.bigType pointer)) [ScalarClight.zero])
      pending temps (.long (taggedWord n)) := by
  subst boxPointer zero
  refine .sequence (.sequence (.next (.call target
    (vs := [.long (Word32.toLong .signed (UInt32.ofNat 0))])
    (fun memory => by first | rfl | (simp only [evalArgs?, evalExpr?]; rfl))
    (Bool.computes_box boxIds _) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set] <;> rfl

/-- The states at which the run of a division function on the scalar objects of small `a` and `b`
stops (`reach_intDivision`), with no pending statement: on `b = 0`, the statement `op.zero` of a
zero divisor, at a reader of `a1` as the scalar object of `a`; otherwise
`return lean_int64_to_int(e);` (`IntArithClight.returnCall`) at an `int64_t` expression `e` that
evaluates to the word of `op.contract.apply a b`. -/
abbrev divisionStop (pointer : Clight.CType) (op : Division) (ids : Identifiers)
    (d : DivisionIdentifiers) (a b : Int)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (statement : Clight.Statement) (pending : List Clight.Statement)
    (temps : TempEnvironment (clightModel program runtime)) : Prop :=
  pending = [] ∧
    ((b = 0 ∧ statement = op.zero pointer ids d.longBox (.variable ids.first pointer) ∧
      ∀ memory, evalExpr? (clightModel program runtime) var temps memory
        (.variable ids.first pointer) = some (.long (taggedWord (intPayload a)))) ∨
    (b ≠ 0 ∧ ∃ e, statement = IntArithClight.returnCall pointer ids.resultTemporary
        (.variable ids.int64ToInt (IntArithClight.int64ToIntType pointer)) [e] ∧
      (∀ memory, evalExpr? (clightModel program runtime) var temps memory e =
        some (.long (UInt64.ofNat ((op.contract.apply a b) % 2 ^ 64).toNat))) ∧
      e.typeOf = ScalarClight.signedLongType))

/-- **The run of the four `Int` division functions of lean.h on two small `Int`s to their last
statement.** In every program whose `lean_is_scalar` at `ids.isScalar` is the adapted external
(`ExternalTarget`) and whose reader of `op` at `op.reader ids d` (`lean_scalar_to_int` for the
quotients, `lean_scalar_to_int64` for the remainders) is
`NatCompareClight.clight1ScalarToIntFunction` at `op.readType` over a `lean_unbox` that is the
inline header's body or the external of its contract (`Unbox.UnboxCall`), at every runtime that
includes the adapted `lean_is_scalar`, the Clight1 body of
`op` (`IntArithClight.Division.function op`, lean.h:2028-2173), from every temporaries and the reader of the parameters `a1` and `a2` as the
scalar objects of every small `a` and every small `b` (`IntSmall`), `b = 0` included, reaches a
state of `divisionStop` (`CallsReach`) when the names of its parameters and of its locals differ
(`names_nodup`): both arguments are scalars, the test `sizeof(void *) == 8` holds, so the 64-bit
branch reads `a` and `b` into its locals; on `b = 0` it stops at the statement of the zero
divisor, and otherwise at `lean_int64_to_int` of the word of `op.contract.apply a b`
(`div?_ofNat_tdiv`, `rem?_ofNat_tmod`, `edivCorrection_word`, `emodFastPath_word`), with no
premise on the result. Neither the 32-bit reads nor the slow path `big` is called. -/
theorem reach_intDivision (op : Division) {ids : Identifiers} {d : DivisionIdentifiers}
    {big : Clight.Ident} {scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      (op.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (temps : TempEnvironment (clightModel program runtime)) :
    CallsReach program runtime (op.function (objectPointer headerIds) ids d big)
      (divisionStop (objectPointer headerIds) op ids d a b)
      (declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
        [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))])
      (op.function (objectPointer headerIds) ids d big).body [] temps := by
  obtain ⟨rest, locals⟩ : ∃ rest, op.variables d = (d.longFirst, ScalarClight.signedLongType) ::
      (d.longSecond, ScalarClight.signedLongType) :: rest := by
    cases op <;> exact ⟨_, rfl⟩
  have nodup := names_nodup
  rw [locals] at nodup
  have first_ne_second : ids.first ≠ ids.second := fun same => by simp [same] at nodup
  have first_ne_x : ids.first ≠ d.longFirst := fun same => by simp [same] at nodup
  have first_ne_y : ids.first ≠ d.longSecond := fun same => by simp [same] at nodup
  have second_ne_x : ids.second ≠ d.longFirst := fun same => by simp [same] at nodup
  have x_ne_y : d.longFirst ≠ d.longSecond := fun same => by simp [same] at nodup
  have longType : scalarTypeBEq ScalarClight.signedLongType ScalarClight.signedLongType = true :=
    rfl
  have firstRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.first (objectPointer headerIds) = some (.long (taggedWord (intPayload a))) :=
    declaredParameterValue?_cons_self _ _
      (NatCompare.objectPointerType_declarationTypeBEq headerIds)
  have secondRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      ids.second (objectPointer headerIds) = some (.long (taggedWord (intPayload b))) := by
    have reads : ∀ {V : Type} (u v : V), declaredParameterValue?
        [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)] [u, v]
        ids.second (objectPointer headerIds) = some v := by
      intro V u v
      have different : decide (ids.first = ids.second) = false :=
        decide_eq_false first_ne_second
      simp only [declaredParameterValue?, List.zip_cons_cons, List.zip_nil_left,
        List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
        NatCompare.objectPointerType_declarationTypeBEq, Option.map_some]
    exact reads _ _
  have xMember : (d.longFirst, ScalarClight.signedLongType) ∈
      (op.function (objectPointer headerIds) ids d big).parameters ++
        (op.function (objectPointer headerIds) ids d big).variables := by
    simp [Division.function, locals]
  have yMember : (d.longSecond, ScalarClight.signedLongType) ∈
      (op.function (objectPointer headerIds) ids d big).parameters ++
        (op.function (objectPointer headerIds) ids d big).variables := by
    simp [Division.function, locals]
  obtain ⟨x, firstWord⟩ : ∃ x, UInt64.ofNat (a % 2 ^ 64).toNat = x := ⟨_, rfl⟩
  obtain ⟨y, secondWord⟩ : ∃ y, UInt64.ofNat (b % 2 ^ 64).toNat = y := ⟨_, rfl⟩
  obtain ⟨u, firstComputes, firstCast⟩ := computes_read op unboxCall firstSmall
  obtain ⟨v, secondComputes, secondCast⟩ := computes_read op unboxCall secondSmall
  rw [firstWord] at firstCast
  rw [secondWord] at secondCast
  -- `lean_is_scalar(a1) && lean_is_scalar(a2)` (`scalarsStatement`), as in
  -- `computes_intBinary_small`.
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, secondRead]; rfl)
    (fun memory => ⟨_, memory, .refl memory,
      isScalar.call (.tagged (IsScalarRuntimeLayer.taggedWord_odd _))⟩) (.next ?_))))
  refine .setTemp (u := .int (UInt32.ofNat 1))
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]; rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  -- `sizeof(void *) == 8`.
  refine .sequence (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true) (fun _ => rfl)
    (fun _ => rfl) ?_
  -- `v1 = reader(a1)`.
  refine .sequence (.sequence (.sequence (.next (.call readerTarget (v := u)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, firstRead]; rfl)
    firstComputes
    (.next (.assign (u := u) (v := .long x) xMember longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) firstCast (.next ?_)))))))
  -- `v2 = reader(a2)`.
  refine .sequence (.sequence (.sequence (.next (.call readerTarget (v := v)
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      first
        | (simp only [evalArgs?, evalExpr?, setVariable, second_ne_x, ↓reduceIte, secondRead]
           <;> rfl)
        | (simp [evalArgs?, evalExpr?, setVariable, second_ne_x, secondRead]))
    secondComputes
    (.next (.assign (u := v) (v := .long y) yMember longType
      (fun _ => by simp [evalExpr?, TempEnvironment.set]) secondCast (.next ?_)))))))
  -- `if (v2 == 0)`.
  refine .sequence (.next ?_)
  by_cases zero : b = 0
  · have equalTrue : FixedWord.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = true := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_true zero
    refine .ifThenElse
      (u := Scalar.valueOfBool (FixedWord.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := true)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalTrue] <;> rfl) ?_
    subst zero
    exact .here ⟨rfl, .inl ⟨rfl, rfl, fun memory => by
      first
        | (simp only [evalExpr?, setVariable, first_ne_y, first_ne_x, ↓reduceIte, firstRead]; done)
        | (simp [evalExpr?, setVariable, first_ne_y, first_ne_x, firstRead]; done)
        | (simp [evalExpr?, setVariable, first_ne_y, first_ne_x, firstRead] <;> rfl)⟩⟩
  · have equalFalse : FixedWord.equal y (Word32.toLong .signed (UInt32.ofNat 0)) = false := by
      rw [← secondWord, equal_zero_ofNat_emod secondSmall] <;> exact decide_eq_false zero
    refine .ifThenElse
      (u := Scalar.valueOfBool (FixedWord.equal y (Word32.toLong .signed (UInt32.ofNat 0))))
      (decision := false)
      (fun _ => by
        first
          | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
          | (simp [evalExpr?, setVariable, longType] <;> rfl))
      (fun _ => by rw [equalFalse] <;> rfl) ?_
    have quotientWord := div?_ofNat_tdiv firstSmall secondSmall zero
    rw [firstWord, secondWord] at quotientWord
    have division : ∀ memory, (clightModel program runtime).binary .div (.long x)
        ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
          some (.long (UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat)) := by
      intro memory
      first
        | (show Option.map _ (FixedWord.div? .signed x y) = _
           rw [quotientWord] <;> rfl)
        | (have quotient : (clightModel program runtime).binary .div (.long x)
              ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
                (FixedWord.div? .signed x y).map (fun word => .long word) := rfl
           rw [quotient, quotientWord] <;> rfl)
    obtain ⟨r0, remainderDefined, remainderValue⟩ := rem?_ofNat_emod firstSmall secondSmall zero
    rw [firstWord, secondWord] at remainderDefined
    have modulo : ∀ memory, (clightModel program runtime).binary .mod (.long x)
        ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
          some (.long r0) := by
      intro memory
      first
        | (show Option.map _ (FixedWord.rem? .signed x y) = _
           rw [remainderDefined] <;> rfl)
        | (have remainder : (clightModel program runtime).binary .mod (.long x)
              ScalarClight.signedLongType (.long y) ScalarClight.signedLongType memory =
                (FixedWord.rem? .signed x y).map (fun word => .long word) := rfl
           rw [remainder, remainderDefined] <;> rfl)
    -- `return lean_int64_to_int(e)` at the word of `op.contract.apply a b`, read from `z` by `e`.
    have reached : ∀ (var' : Clight.Ident → Clight.CType →
        Option (clightModel program runtime).Value)
        (temps' : TempEnvironment (clightModel program runtime)) (e : Clight.Expr),
        (∀ memory, evalExpr? (clightModel program runtime) var' temps' memory e =
          some (.long (UInt64.ofNat ((op.contract.apply a b) % 2 ^ 64).toNat))) →
        e.typeOf = ScalarClight.signedLongType →
        CallsReach program runtime (op.function (objectPointer headerIds) ids d big)
          (divisionStop (objectPointer headerIds) op ids d a b) var'
          (IntArithClight.returnCall (objectPointer headerIds) ids.resultTemporary
            (.variable ids.int64ToInt (IntArithClight.int64ToIntType (objectPointer headerIds)))
            [e]) [] temps' :=
      fun _ _ e read typed => .here ⟨rfl, .inr ⟨zero, e, rfl, read, typed⟩⟩
    have direct : ∀ (var' : Clight.Ident → Clight.CType →
        Option (clightModel program runtime).Value) (z : Clight.Ident) (w : UInt64)
        (temps' : TempEnvironment (clightModel program runtime)) memory,
        evalExpr? (clightModel program runtime)
          (setVariable var' z ScalarClight.signedLongType (.long w)) temps' memory
          (.variable z ScalarClight.signedLongType) = some (.long w) := by
      intro var' z w temps' memory
      first
        | (simp only [evalExpr?, setVariable, ↓reduceIte, longType]; done)
        | (simp [evalExpr?, setVariable, longType]; done)
        | (simp [evalExpr?, setVariable, longType] <;> rfl)
    cases op
    -- `return lean_int64_to_int(v1 / v2)`.
    · exact reached _ _ (.binary .div (.variable d.longFirst ScalarClight.signedLongType)
          (.variable d.longSecond ScalarClight.signedLongType) ScalarClight.signedLongType)
        (fun memory => by
          first
            | (simp only [evalExpr?, setVariable, x_ne_y, ↓reduceIte, longType,
                Clight.Expr.typeOf, division, Division.contract,
                Runtime.Contract.IntArith.apply]; done)
            | (simp [evalExpr?, setVariable, x_ne_y, longType, division, Division.contract,
                Runtime.Contract.IntArith.apply]; done))
        rfl
    -- `return lean_int64_to_int(v1 % v2)`.
    · have tmodWord := rem?_ofNat_tmod firstSmall secondSmall zero
      rw [firstWord, secondWord, remainderDefined] at tmodWord
      have r0Word : r0 = UInt64.ofNat ((a.tmod b) % 2 ^ 64).toNat := Option.some.inj tmodWord
      subst r0Word
      exact reached _ _ (.binary .mod (.variable d.longFirst ScalarClight.signedLongType)
          (.variable d.longSecond ScalarClight.signedLongType) ScalarClight.signedLongType)
        (fun memory => by
          first
            | (simp only [evalExpr?, setVariable, x_ne_y, ↓reduceIte, longType,
                Clight.Expr.typeOf, modulo, Division.contract,
                Runtime.Contract.IntArith.apply]; done)
            | (simp [evalExpr?, setVariable, x_ne_y, longType, modulo, Division.contract,
                Runtime.Contract.IntArith.apply]; done))
        rfl
    -- `q = n / d; r = n % d; if (r < 0) q = (d > 0) ? q - 1 : q + 1;
    -- return lean_int64_to_int(q);`
    · have x_ne_q : d.longFirst ≠ d.longQuotient := fun same => by
        simp [Division.variables, same] at names_nodup
      have y_ne_q : d.longSecond ≠ d.longQuotient := fun same => by
        simp [Division.variables, same] at names_nodup
      have y_ne_r : d.longSecond ≠ d.longRemainder := fun same => by
        simp [Division.variables, same] at names_nodup
      have q_ne_r : d.longQuotient ≠ d.longRemainder := fun same => by
        simp [Division.variables, same] at names_nodup
      have qMember : (d.longQuotient, ScalarClight.signedLongType) ∈
          (Division.function .ediv (objectPointer headerIds) ids d big).parameters ++
            (Division.function .ediv (objectPointer headerIds) ids d big).variables := by
        simp [Division.function, Division.variables]
      have rMember : (d.longRemainder, ScalarClight.signedLongType) ∈
          (Division.function .ediv (objectPointer headerIds) ids d big).parameters ++
            (Division.function .ediv (objectPointer headerIds) ids d big).variables := by
        simp [Division.function, Division.variables]
      have corrected := edivCorrection_word secondSmall zero remainderValue
      rw [secondWord, ← toLong_zero] at corrected
      obtain ⟨q0, quotientValue⟩ : ∃ q0, UInt64.ofNat ((a.tdiv b) % 2 ^ 64).toNat = q0 :=
        ⟨_, rfl⟩
      rw [quotientValue] at corrected division
      rw [show Division.ediv.contract.apply a b = a / b from rfl] at reached
      -- `q = n / d`.
      refine .sequence (.sequence (.next (.assign (u := .long q0) (v := .long q0) qMember
        longType
        (fun memory => by
          first
            | (simp only [evalExpr?, setVariable, x_ne_y, ↓reduceIte, longType,
                Clight.Expr.typeOf, division]; done)
            | (simp [evalExpr?, setVariable, x_ne_y, longType, division]; done))
        (fun _ => rfl) (.next ?_))))
      -- `r = n % d`.
      refine .sequence (.sequence (.next (.assign (u := .long r0) (v := .long r0) rMember
        longType
        (fun memory => by
          first
            | (simp only [evalExpr?, setVariable, x_ne_y, x_ne_q, y_ne_q, ↓reduceIte, longType,
                Clight.Expr.typeOf, modulo]; done)
            | (simp [evalExpr?, setVariable, x_ne_y, x_ne_q, y_ne_q, longType, modulo]; done))
        (fun _ => rfl) (.next ?_))))
      refine .sequence (.sequence (.next ?_))
      cases negative : FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) with
      | false =>
        have notNegative :
            ¬ (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) = true) := by
          rw [negative]; decide
        rw [ite_eq_right notNegative] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
          (decision := false)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, longType] <;> rfl))
          (fun _ => by rw [negative] <;> rfl) (.next ?_)
        exact reached _ _ (.variable d.longQuotient ScalarClight.signedLongType)
          (fun memory => by
            rw [← corrected]
            first
              | (simp only [evalExpr?, setVariable, q_ne_r, ↓reduceIte, longType]; done)
              | (simp [evalExpr?, setVariable, q_ne_r, longType]; done)
              | (simp [evalExpr?, setVariable, q_ne_r, longType] <;> rfl))
          rfl
      | true =>
        rw [ite_eq_left negative] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
          (decision := true)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, longType] <;> rfl))
          (fun _ => by rw [negative] <;> rfl) ?_
        refine .sequence (.sequence (.next ?_))
        have assignment : ∀ (t : UInt64), t = UInt64.ofNat ((a / b) % 2 ^ 64).toNat →
            ∀ (var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
              (temps' : TempEnvironment (clightModel program runtime)),
            CallsReach program runtime
              (Division.function .ediv (objectPointer headerIds) ids d big)
              (divisionStop (objectPointer headerIds) .ediv ids d a b) var'
              .skip [.assign (.variable d.longQuotient ScalarClight.signedLongType)
                  (.tempVariable d.longCorrection ScalarClight.signedLongType),
                IntArithClight.returnCall (objectPointer headerIds) ids.resultTemporary
                  (.variable ids.int64ToInt
                    (IntArithClight.int64ToIntType (objectPointer headerIds)))
                  [.variable d.longQuotient ScalarClight.signedLongType]]
              (temps'.set d.longCorrection (.long t)) := by
          intro t value var' temps'
          refine .next (.assign (u := .long t) (v := .long t) qMember longType
            (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_))
          exact reached _ _ (.variable d.longQuotient ScalarClight.signedLongType)
            (fun memory => by rw [← value]; exact direct _ _ _ _ memory) rfl
        cases positive : FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y with
        | false =>
          have notPositive :
              ¬ (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y = true) := by
            rw [positive]; decide
          rw [ite_eq_right notPositive] at corrected
          refine .ifThenElse
            (u := Scalar.valueOfBool (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
            (decision := false)
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, y_ne_q, ↓reduceIte, longType] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, y_ne_q, longType] <;> rfl))
            (fun _ => by rw [positive] <;> rfl) ?_
          refine .sequence (.next (.setTemp
            (u := .long (FixedWord.add q0 (Word32.toLong .signed (UInt32.ofNat 1))))
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, q_ne_r, ↓reduceIte, longType,
                    Clight.Expr.typeOf] <;> rfl)
                | (simp [evalExpr?, setVariable, q_ne_r, longType] <;> rfl))
            (assignment _ corrected _ _)))
        | true =>
          rw [ite_eq_left positive] at corrected
          refine .ifThenElse
            (u := Scalar.valueOfBool (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
            (decision := true)
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, y_ne_q, ↓reduceIte, longType] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, y_ne_q, longType] <;> rfl))
            (fun _ => by rw [positive] <;> rfl) ?_
          refine .sequence (.next (.setTemp
            (u := .long (FixedWord.sub q0 (Word32.toLong .signed (UInt32.ofNat 1))))
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, q_ne_r, ↓reduceIte, longType,
                    Clight.Expr.typeOf] <;> rfl)
                | (simp [evalExpr?, setVariable, q_ne_r, longType] <;> rfl))
            (assignment _ corrected _ _)))
    -- `r = n % d; if (r < 0) r = (d > 0) ? r + d : r - d; return lean_int64_to_int(r);`
    · have y_ne_r : d.longSecond ≠ d.longRemainder := fun same => by
        simp [Division.variables, same] at names_nodup
      have rMember : (d.longRemainder, ScalarClight.signedLongType) ∈
          (Division.function .emod (objectPointer headerIds) ids d big).parameters ++
            (Division.function .emod (objectPointer headerIds) ids d big).variables := by
        simp [Division.function, Division.variables]
      have corrected := emodCorrection_word secondSmall zero remainderValue
      rw [secondWord, ← toLong_zero] at corrected
      rw [show Division.emod.contract.apply a b = a % b from rfl] at reached
      -- `r = n % d`.
      refine .sequence (.sequence (.next (.assign (u := .long r0) (v := .long r0) rMember
        longType
        (fun memory => by
          first
            | (simp only [evalExpr?, setVariable, x_ne_y, ↓reduceIte, longType,
                Clight.Expr.typeOf, modulo]; done)
            | (simp [evalExpr?, setVariable, x_ne_y, longType, modulo]; done))
        (fun _ => rfl) (.next ?_))))
      refine .sequence (.sequence (.next ?_))
      cases negative : FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) with
      | false =>
        have notNegative :
            ¬ (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0)) = true) := by
          rw [negative]; decide
        rw [ite_eq_right notNegative] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
          (decision := false)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, longType] <;> rfl))
          (fun _ => by rw [negative] <;> rfl) (.next ?_)
        exact reached _ _ (.variable d.longRemainder ScalarClight.signedLongType)
          (fun memory => by rw [← corrected]; exact direct _ _ _ _ memory) rfl
      | true =>
        rw [ite_eq_left negative] at corrected
        refine .ifThenElse
          (u := Scalar.valueOfBool (FixedWord.signedLess r0 (Word32.toLong .signed (UInt32.ofNat 0))))
          (decision := true)
          (fun _ => by
            first
              | (simp only [evalExpr?, setVariable, ↓reduceIte, longType] <;> rfl)
              | (simp [evalExpr?, setVariable, longType] <;> rfl))
          (fun _ => by rw [negative] <;> rfl) ?_
        refine .sequence (.sequence (.next ?_))
        have assignment : ∀ (t : UInt64), t = UInt64.ofNat ((a % b) % 2 ^ 64).toNat →
            ∀ (var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
              (temps' : TempEnvironment (clightModel program runtime)),
            CallsReach program runtime
              (Division.function .emod (objectPointer headerIds) ids d big)
              (divisionStop (objectPointer headerIds) .emod ids d a b) var'
              .skip [.assign (.variable d.longRemainder ScalarClight.signedLongType)
                  (.tempVariable d.longCorrection ScalarClight.signedLongType),
                IntArithClight.returnCall (objectPointer headerIds) ids.resultTemporary
                  (.variable ids.int64ToInt
                    (IntArithClight.int64ToIntType (objectPointer headerIds)))
                  [.variable d.longRemainder ScalarClight.signedLongType]]
              (temps'.set d.longCorrection (.long t)) := by
          intro t value var' temps'
          refine .next (.assign (u := .long t) (v := .long t) rMember longType
            (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_))
          exact reached _ _ (.variable d.longRemainder ScalarClight.signedLongType)
            (fun memory => by rw [← value]; exact direct _ _ _ _ memory) rfl
        cases positive : FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y with
        | false =>
          have notPositive :
              ¬ (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y = true) := by
            rw [positive]; decide
          rw [ite_eq_right notPositive] at corrected
          refine .ifThenElse
            (u := Scalar.valueOfBool (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
            (decision := false)
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, ↓reduceIte, longType] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, longType] <;> rfl))
            (fun _ => by rw [positive] <;> rfl) ?_
          refine .sequence (.next (.setTemp (u := .long (FixedWord.sub r0 y))
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, ↓reduceIte, longType,
                    Clight.Expr.typeOf] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, longType] <;> rfl))
            (assignment _ corrected _ _)))
        | true =>
          rw [ite_eq_left positive] at corrected
          refine .ifThenElse
            (u := Scalar.valueOfBool (FixedWord.signedLess (Word32.toLong .signed (UInt32.ofNat 0)) y))
            (decision := true)
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, ↓reduceIte, longType] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, longType] <;> rfl))
            (fun _ => by rw [positive] <;> rfl) ?_
          refine .sequence (.next (.setTemp (u := .long (FixedWord.add r0 y))
            (fun _ => by
              first
                | (simp only [evalExpr?, setVariable, y_ne_r, ↓reduceIte, longType,
                    Clight.Expr.typeOf] <;> rfl)
                | (simp [evalExpr?, setVariable, y_ne_r, longType] <;> rfl))
            (assignment _ corrected _ _)))


/-- **The four `Int` division functions of lean.h on two small `Int`s.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external (`ExternalTarget`), whose reader of
`op` at `op.reader ids d` (`lean_scalar_to_int` for the quotients, `lean_scalar_to_int64` for the
remainders) is `NatCompareClight.clight1ScalarToIntFunction` at `op.readType` over a
`lean_unbox` that is the inline header's body or the external of its contract
(`Unbox.UnboxCall`), whose `lean_int64_to_int` at `ids.int64ToInt` is
`IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64, whose `lean_box`
is that Clight1 `lean_box` for the quotients (`zeroBoxTarget`), and whose `lean_object *` is that
of `headerIds` and of LP64 (`boxPointer`), at every runtime that includes the adapted
`lean_is_scalar`, the Clight1 body of `op` (`IntArithClight.Division.function op`, lean.h:2028-2173)
has an execution returning, on the scalar objects of every small `a` and every small `b`
(`IntSmall`), `b = 0` included, the scalar object of `op.contract.apply a b` when that is small
(`resultSmall`; `apply_small_of_remainder` gives it for the remainders), when the names of its
parameters `a1` and `a2` and of its locals differ (`names_nodup`). `Computes` gives, for every
initial memory, a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory, and says nothing about the other executions. The execution runs to a state of
`divisionStop` (`reach_intDivision`): on `b = 0` it returns `lean_box(0)` (`Int.tdiv_zero`,
`Int.ediv_zero`) or `a1` (`Int.tmod_zero`, `Int.emod_zero`), and otherwise `lean_int64_to_int` of
the word of `op.contract.apply a b`, which returns its scalar object
(`computes_int64ToInt_small`). Neither the 32-bit reads nor the slow path `big` is called, so the
row has no premise on them. -/
theorem computes_intDivision_small (op : Division) {ids : Identifiers} {d : DivisionIdentifiers}
    {big : Clight.Ident} {scalarUnbox scalarArgument scalarTemporary : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (readerTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      (op.reader ids d)
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType))
    (unboxCall : Unbox.UnboxCall program runtime
      (NatCompareClight.clight1ScalarToIntFunction (objectPointer headerIds) scalarUnbox
        scalarArgument scalarTemporary op.readType) scalarUnbox (objectPointer headerIds))
    (int64ToIntTarget : CallTarget program (op.function (objectPointer headerIds) ids d big)
      ids.int64ToInt (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (zeroBoxTarget : op.quotient = true →
      CallTarget program (op.function (objectPointer headerIds) ids d big) ids.box
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (resultSmall : IntSmall (op.contract.apply a b)) :
    Computes program runtime (op.function (objectPointer headerIds) ids d big)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (op.contract.apply a b)))) := by
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue?
      [(ids.first, objectPointer headerIds), (ids.second, objectPointer headerIds)]
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))])
    (by simpa [Division.function] using names_nodup)
    (fun _ member => by
      simp only [Division.function, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps =>
      (reach_intDivision op names_nodup isScalarTarget readerTarget unboxCall isScalar
        firstSmall secondSmall temps).callsReturn ?_
  rintro var' statement pending temps' ⟨rfl, ⟨zero, rfl, read⟩ | ⟨-, e, rfl, value, typed⟩⟩
  · subst zero
    cases op
    -- `return lean_box(0)`.
    · exact callsReturn_boxZero boxIds (zeroBoxTarget rfl) boxPointer
        (by
          rw [show Division.tdiv.contract.apply a 0 = 0 from Int.tdiv_zero a]
          first | rfl | decide)
    -- `return a1`.
    · rw [show Division.tmod.contract.apply a 0 = a from Int.tmod_zero a]
      refine .sequence (.next ?_)
      refine .tail fun memory => ?_
      first
        | (simp [execStmt?, read] <;> rfl)
        | (simp only [execStmt?, read, Option.bind_some] <;> rfl)
    · exact callsReturn_boxZero boxIds (zeroBoxTarget rfl) boxPointer
        (by
          rw [show Division.ediv.contract.apply a 0 = 0 from Int.ediv_zero a]
          first | rfl | decide)
    · rw [show Division.emod.contract.apply a 0 = a from Int.emod_zero a]
      refine .sequence (.next ?_)
      refine .tail fun memory => ?_
      first
        | (simp [execStmt?, read] <;> rfl)
        | (simp only [execStmt?, read, Option.bind_some] <;> rfl)
  -- `return lean_int64_to_int(e)` at the word of `op.contract.apply a b`.
  refine .sequence (.sequence (.next (.call int64ToIntTarget
    (vs := [.long (UInt64.ofNat ((op.contract.apply a b) % 2 ^ 64).toNat)])
    (fun memory => by
      show evalArgs? _ _ _ _ [e] [ScalarClight.signedLongType] = _
      simp only [evalArgs?, value, typed] <;> rfl)
    (computes_int64ToInt_small boxIds boxTarget boxPointer resultSmall) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set] <;> rfl

end Row

end CertiLean.Tactic.Header.IntArith
