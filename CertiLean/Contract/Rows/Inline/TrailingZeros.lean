/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.TrailingWord
public meta import CertiLean.Contract.Rows.Inline.TrailingWord

/-!
# The natural and signed trailing-zero counters

Clight transcriptions of the two extern bodies in Lean 4.37.0's
runtime/object.cpp, with the LP64 helper bodies from lean.h. The only
external operations are the scalar tag test, the standard library and MPZ
bit operations, and the allocator for a large size_t result.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.TrailingZeros

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.ScalarClight (signedIntType uint8Type)
open CertiLean.Source.Model (IntSmall intPayload NumberOp)
open ObjectBody (object size var t1 t2 t3 t4 object_same defined)
open Contract (NumberDomain)

local notation "cName" => LP64ClightContext.sourceIdentifier
local notation "lp64" => Program.GeneratedMainInlineHeader.identifiers

/-- Scalar decoders on LP64 (lean.h:368 and 1969–1975). -/
def decode : NumberDomain → ObjectBody.Called
  | .nat => ⟨t2, Inline.unbox.1, ObjectBody.unbox, [var "a" object]⟩
  | .int => ⟨t2, cName NatCompareClight.scalarToIntName, ObjectBody.scalarToInt, [var "a" object]⟩

/-- In the signed case the conversion to size_t happens before counting. -/
def argument : NumberDomain → Clight.Expr
  | .nat => .tempVariable t2 size
  | .int => .cast (.tempVariable t2 signedIntType) size

/-- Both branches pass their size_t result through lean_usize_to_nat. -/
def finish : Clight.Statement :=
  .sequence (ObjectBody.Called.statement
    ⟨t4, cName "lean_usize_to_nat", ToNat.usizeFunction, [.tempVariable t3 size]⟩)
    (.return (some (.tempVariable t4 object)))

/-- Lean 4.37.0, runtime/object.cpp, lines 1736–1745. The ternary's
result is in t3. The MPZ method call is represented by its word operation.
```cpp
extern "C" LEAN_EXPORT lean_obj_res lean_nat_trailing_zeros(b_lean_obj_arg a) {
    return lean_usize_to_nat(lean_is_scalar(a)
        ? trailing_zeros(lean_unbox(a)) : mpz_value(a).trailing_zeros());
}

extern "C" LEAN_EXPORT lean_obj_res lean_int_trailing_zeros(b_lean_obj_arg a) {
    return lean_usize_to_nat(lean_is_scalar(a)
        ? trailing_zeros(static_cast<size_t>(lean_scalar_to_int(a))) : mpz_value(a).trailing_zeros());
}
``` -/
def function (d : NumberDomain) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object)]
  variables := []
  temporaries := [(t4, object), (t3, size), (t2, (decode d).function.returnType), (t1, uint8Type)]
  body := .sequence (ObjectBody.testScalar t1 (var "a" object)) <| .sequence
    (.ifThenElse (.tempVariable t1 uint8Type)
      (.sequence (decode d).statement (ObjectBody.Called.statement
        ⟨t3, cName "trailing_zeros", helper, [argument d]⟩))
      (.call (some t3) (.variable (cName mpz.spec.name)
        (.function [object] size Clight.defaultCallingConvention)) [var "a" object]))
    finish

/-- The precise callees of the selected body. Neither counter is a premise. -/
def code (d : NumberDomain) : Code where
  symbol := (Contract.Number.trailingOp d).symbol
  function := function d
  callees := [Inline.isScalar, Inline.unbox, defined "trailing_zeros" helper,
    coldFunction library, coldFunction mpz] ++
    (ToNat.code .usize).definitions ++
    (match d with
      | .nat => []
      | .int => [defined NatCompareClight.scalarToIntName ObjectBody.scalarToInt])
  contracts := [library, mpz, allocate]

/-- The code has no duplicate names or self-assumptions. -/
theorem sound (d : NumberDomain) : (code d).Sound := by
  constructor <;> cases d <;> decide +kernel

variable {p : CheckedProgram} {rt : Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {m : Memory.State} {d : NumberDomain}

/-- The linked result converter and all its dependencies are present. -/
theorem includesConverter (within : (code d).In p) : (ToNat.code .usize).In p :=
  within.part (fun _ h => List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ h))) (List.nil_subset _) (List.nil_subset _)

/-- The common final call and return. The count in t3 is passed as a
size_t and the returned natural still exists after the frame is freed. -/
theorem finishRun (setting : Setting (code d) p rt ids ghost m)
    {body current : Memory.State} {locals : LocalEnvironment (clightModel p rt)}
    {temps : TempEnvironment (clightModel p rt)} {reader : Reader} {n : Nat}
    (entered : m.PreservesExistingBlocks body) (reached : body.PreservesExistingBlocks current)
    (fits : n < 2 ^ 64) (count : temps t3 = some (.long (UInt64.ofNat n))) :
    BodyRuns p rt (function d) locals (fun block => body.nextBlock.toNat ≤ block.toNat)
      (fun exit v => ∀ final, Leaves m body exit final → ReturnsNat ghost m n final v)
      true finish [] current reader temps := by
  have within := includesConverter setting.within
  have converted := convert (m := current) within setting.framed setting.contracts
    (.tail _ (.tail _ (.head _))) (fun t h => setting.ready t (entered.trans (reached.trans h)))
    (UInt64.ofNat n)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at converted
  obtain ⟨v, _, kept, result, run⟩ := converted
  have target : CallTarget p (function d) (cName "lean_usize_to_nat") ToNat.usizeFunction :=
    ⟨within.nodup, within.defines List.mem_cons_self, by cases d <;> decide +kernel⟩
  exact .sequence <| .callBack target
    (HasValues.cons (.temporary count) (fun _ => rfl) .nil current (.refl _))
    (kept.outside _) run <| .next <|
    .return (value?_set ..) (NatArithBig.castedValue_of_natOf lp64 result.1 _)
      fun final leaves => (result.earlier reached).leaves setting.framed entered leaves

/-- The non-scalar branch reads an MPZ in any heap preserving the input.
The pointer remains borrowed across the read. -/
theorem heap (setting : Setting (code d) p rt ids ghost m) {b : Block} {i : Int}
    (read : ∀ later, m.PreservesExistingBlocks later → ghost.mpzOf later b = some i)
    (nonzero : i ≠ 0) (fits : i.trailingZeros < 2 ^ 64) :
    Returned p rt (function d) [.pointer b Offset.zero] m (ReturnsNat ghost m i.trailingZeros) := by
  have within := setting.within
  refine returned_of_bodyRuns (List.pairwise_singleton _ _)
    (fun _ h => by cases List.mem_singleton.mp h; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ fun {_ temps body} entered _ => ?_
  have target : ExternalTarget p (function d) (cName mpz.spec.name) mpz.external
      [object] size Clight.defaultCallingConvention :=
    ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      by cases d <;> decide +kernel⟩
  have tag := setting.data.isScalar.call (IsScalarRuntimeLayer.Call.heap
    (block := b) (offset := Offset.zero) (memory := body) (by decide))
  have result := mpzCall setting.contracts (.tail _ (.head _)) (read _ entered) nonzero fits
  exact .sequence <|
    .external ⟨within.nodup, within.callee (.head _), by cases d <;> decide +kernel⟩
      (HasValues.cons (.first object_same) (fun _ => rfl) .nil body (.refl _))
      (.refl _ _) tag <| .next <| .sequence <|
    .ifThenElse (u := .int 0) (decision := false) (value?_set ..) rfl <|
    .external target (HasValues.cons (.first object_same) (fun _ => rfl) .nil body (.refl _))
      (.refl _ _) result <| .next <| finishRun setting entered (.refl _) fits rfl

/-- The scalar branches differ only in their decoder and its conversion
to size_t. Both call the checked word helper, then the result converter. -/
theorem scalar (setting : Setting (code d) p rt ids ghost m)
    {w u : UInt64} {v : Value} (odd : w % 2 = 1)
    (run : Computes p rt (decode d).function [.long w] v)
    (arg : ∀ (reader : Reader) (temps : TempEnvironment (clightModel p rt)) later,
      HasValue p rt later reader (temps.set (decode d).temporary v) (argument d) (.long u)) :
    Returned p rt (function d) [.long w] m (ReturnsNat ghost m u.toNat.trailingZeros) := by
  have within := setting.within
  refine returned_of_bodyRuns (List.pairwise_singleton _ _)
    (fun _ h => by cases List.mem_singleton.mp h; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ fun {_ temps body} entered _ => ?_
  have decoder : CallTarget p (function d) (decode d).name (decode d).function := by
    refine ⟨within.nodup, within.callee ?_, by cases d <;> decide +kernel⟩
    cases d with
    | nat => exact .tail _ (.head _)
    | int => exact List.mem_append_right _ List.mem_cons_self
  have target : CallTarget p (function d) (cName "trailing_zeros") helper :=
    ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by cases d <;> decide +kernel⟩
  obtain ⟨_, next, kept, rfl, read⟩ :=
    run.returned body (R := fun _ x => x = v) (fun _ => rfl)
  obtain ⟨counted, safe, count⟩ := (helperReads
    ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel⟩
    setting.contracts (.head _) next u).meets
  have fits : u.toNat.trailingZeros < 2 ^ 64 := by
    by_cases zero : u = 0
    · subst u
      decide
    exact Nat.lt_trans (small zero) (by decide)
  refine .sequence <|
    .external ⟨within.nodup, within.callee (.head _), by cases d <;> decide +kernel⟩
      (HasValues.cons (.first object_same) (fun _ => rfl) .nil body (.refl _))
      (.refl _ _) (setting.data.isScalar.call (.tagged odd)) <| .next <| .sequence <|
    .ifThenElse (u := .int 1) (decision := true) (value?_set ..) rfl <|
    .sequence <| .callBack decoder ?_ (kept.outside _) read <| .next <|
    .callBack target (HasValues.cons (arg _ _ _) (fun _ => by cases d <;> rfl) .nil next (.refl _))
      (safe.outside _) count <| .next <| finishRun setting entered (kept.trans safe) fits rfl
  cases d <;> exact HasValues.cons (.first object_same) (fun _ => rfl) .nil body (.refl _)

/-- A represented natural is either unboxed directly or read by the MPZ
method. The source step already supplies the size_t bound. -/
theorem natural (setting : Setting (code .nat) p rt ids ghost m) {x : Value} {n : Nat}
    (passed : ∀ later, m.PreservesExistingBlocks later → ghost.natOf later x = some n)
    (fits : n.trailingZeros < 2 ^ 64) :
    Returned p rt (function .nat) [x] m (ReturnsNat ghost m n.trailingZeros) := by
  rcases OfNat.nat_shape (passed _ (.refl _)) with ⟨smallNat, rfl⟩ | ⟨b, rfl⟩
  · have returns := scalar setting (u := taggedWord n >>> 1) (MpzGhost.taggedWord_odd smallNat)
      (Unbox.computes_unbox lp64 _)
      (fun _ _ _ => .temporary (ite_eq_left rfl))
    rw [MpzGhost.taggedWord_shiftRight_toNat smallNat] at returns
    exact returns
  have large := (NatArithRun.mpzOf_of_natOf (passed _ (.refl _))).1
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  exact heap setting
    (fun t h => (NatArithRun.mpzOf_of_natOf (passed t h)).2)
    (by omega) fits

/-- An integer scalar is decoded as an int and then sign extended.
Negative heap values and positive ones use the same first-bit rule. -/
theorem signed (setting : Setting (code .int) p rt ids ghost m) {x : Value} {i : Int}
    (passed : ∀ later, m.PreservesExistingBlocks later → ghost.intOf later x = some i)
    (fits : i.trailingZeros < 2 ^ 64) :
    Returned p rt (function .int) [x] m (ReturnsNat ghost m i.trailingZeros) := by
  rcases OfNat.int_shape (passed _ (.refl _)) with ⟨smallInt, rfl⟩ | ⟨b, rfl⟩
  · have bound : intPayload i < Source.Model.bound :=
      Nat.lt_trans (Source.Model.intPayload_lt i) (by decide)
    have decoder : CallTarget p ObjectBody.scalarToInt Inline.unbox.1
        (GeneratedMain.Clight1Header.unboxFunction lp64) :=
      ⟨setting.within.nodup, setting.within.callee (.tail _ (.head _)), by decide +kernel⟩
    have returns := scalar setting
      (u := Word32.toLong .signed (Word64.lowWord (taggedWord (intPayload i) >>> 1)))
      (MpzGhost.taggedWord_odd bound)
      (NatCompare.computes_scalarToInt (headerIds := lp64) decoder _)
      (fun _ _ _ => .cast (.temporary (ite_eq_left rfl)) fun _ => rfl)
    rw [scalarCount smallInt] at returns
    exact returns
  have large := (IntArithRun.mpzOf_of_intOf (passed _ (.refl _))).1
  exact heap setting (fun t h => (IntArithRun.mpzOf_of_intOf (passed t h)).2)
    (fun h => large (h ▸ (show IntSmall 0 by decide))) fits

/-- Both runtime bodies implement all steps of the existing number table.
The zero input gives a represented call at each of the two domains. -/
theorem refines (d : NumberDomain) :
    Refines (NumberOp.table.Step (Contract.Number.trailingOp d)) MpzTied (code d) where
  run := by
    intro p within ids rt ghost entry route data contracts args state final result step
    cases d <;> obtain ⟨a, v, rfl, rep, fits, literal⟩ := step
    all_goals
      refine Outcome.run (b := a.trailingZeros) route (fun _ _ _ _ rel tied related => ?_) literal
      cases related with
      | cons head tail =>
        cases tail
        have setting := setting_of within route data contracts rel tied
        have passed := Argument.passed (a := a) route rel tied rep head
        first | exact natural setting passed fits | exact signed setting passed fits
  foreign := (sound d).foreign
  covered := by
    obtain ⟨s, x, literal⟩ := Source.Model.natLiteral_exists Sample.state 0
    refine Sample.covers (sound d).names (sound d).placed Sample.mpzTied
      ⟨[.tagged 0], s, x, ?_, by cases d <;> passes⟩
    cases d with
    | nat => exact ⟨0, _, rfl, Sample.natZero, by decide, literal⟩
    | int => exact ⟨0, _, rfl, Sample.intZero, by decide, literal⟩

/-- The unsigned counter uses lean_unbox on its scalar branch. -/
@[inline_row Nat.trailingZeros]
theorem natRefines :
    Refines (NumberOp.table.Step .natTrailingZeros) MpzTied (code .nat) :=
  refines .nat

/-- The signed counter uses lean_scalar_to_int before the unsigned cast. -/
@[inline_row Int.trailingZeros]
theorem intRefines :
    Refines (NumberOp.table.Step .trailingZeros) MpzTied (code .int) :=
  refines .int

end CertiLean.Tactic.Header.Inline.TrailingZeros
