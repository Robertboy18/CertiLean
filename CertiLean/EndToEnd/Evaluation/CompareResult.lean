/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareLiteral

/-!
# A comparison returning its result byte

Both object arguments may be locals computed by previous header calls.
The actual caller's return reuses the checked direct-call execution.
-/

@[expose] public section

namespace CertiLean.EmitC.CompareBranch

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open NatCompareClight (Identifiers)

local notation "byte" => ScalarClight.uint8Type
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- Only the comparison target, result slot and temporary enter the final call. -/
def Test.call (t : Test) : DirectCall.Layout :=
  ⟨[], [], t.dec, t.dst, t.dst, t.tmp⟩

/-- Call the comparison on two object locals, then return the resulting byte. -/
def Test.tail (t : Test) (x y : Clight.Ident) : Clight.Statement :=
  let call := t.call.call byte [object, object] [.variable x object, .variable y object]
  let dst := Clight.Expr.variable t.dst byte
  .sequence (.sequence (.sequence .skip call) (.assign dst (.tempVariable t.tmp byte)))
    (.sequence .skip (.return (some dst)))

variable {p : CheckedProgram} {rt : Interface} {locals : LocalEnvironment (clightModel p rt)}
  {fn : Clight.Function} {xs : List Value} {temps : TempEnvironment (clightModel p rt)}
  {m initial current : Memory.State}

/-- Run the final comparison from any live caller frame. No comparison
helper can invalidate the caller's locals or the original input objects. -/
theorem Test.finish {t : Test} {c : NatComparison} {ids : Identifiers}
    {x y : Clight.Ident} {a b : Int} {u v : Value}
    (ok : Valid p fn t c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (left : BinaryTest.Stable c m u a) (right : BinaryTest.Stable c m v b)
    (entry : Laws.Clight1FunctionEntry p rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals p rt locals m current)
    (result : fn.returnType = byte)
    (first : Reads p rt locals current x u) (second : Reads p rt locals current y v)
    (latest : TempEnvironment (clightModel p rt)) :
    Returns p rt fn locals m (t.tail x y) latest current (c.test a b).toUInt8 := by
  obtain ⟨exit, ext, resume⟩ := NatComparison.dec_callReturn ok.slice scalar contracts
    (x := u) (y := v) (a := a) (b := b) current
    (fun z h => left z (frame.preserved.trans h)) (fun z h => right z (frame.preserved.trans h))
  let value := Value.int (c.test a b).toUInt8.toUInt32
  have eq : Value.int (if c.test a b then 1 else 0) = value := by
    unfold value
    cases c.test a b <;> rfl
  rw [eq] at resume
  obtain ⟨_, lu, ru⟩ := first
  obtain ⟨_, lv, rv⟩ := second
  have passed : EvalExprList (clightModel p rt) locals latest current
      [.variable x object, .variable y object] [object, object] [u, v] :=
    .cons (.lvalue (.local lu) ru) (NatComparison.cast_of_read (c := c) (left m (.refl m)) _)
      (.cons (.lvalue (.local lv) rv) (NatComparison.cast_of_read (c := c) (right m (.refl m)) _) .nil)
  obtain ⟨final, w, kept, rfl, tr, steps⟩ := DirectCall.finish (l := t.call)
    (out := fun _ w => w = value) (owned := fun _ => False)
    entry (.int _ _ _) result.symm ok.slice.namesNodup ok.member ok.absent rfl ok.localVar
    passed (fun _ h => h.elim) frame.allocated (frame.preserved.outside _)
    ⟨exit, value, ext.outside _, (UIntWidth.uint8.canonical _).cast_eq, fun _ _ => rfl, resume⟩
  exact ⟨final, kept.preservesExistingBlocks (fun _ _ h => h), _,
    .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence steps⟩

/-- A literal may occur on either side of a comparison. -/
structure Predicate where
  lit : Literal
  test : Test
  left : Bool

/-- The emitted argument order is checked against this statement. -/
def Predicate.statement (q : Predicate) (x : Clight.Ident) : Clight.Statement :=
  q.lit.setup (if q.left then q.test.tail q.lit.dst x else q.test.tail x q.lit.dst)

/-- Apply the comparison at the natural-number source type. -/
def Predicate.eval (q : Predicate) (c : NatComparison) (n : Nat) : Bool :=
  if q.left then Tactic.Header.NatCompare.natTest c q.lit.value.toNat n
  else Tactic.Header.NatCompare.natTest c n q.lit.value.toNat

/-- The literal and comparison helpers never shadow a local variable.
The numeric input is preserved while the literal is being prepared. -/
structure Predicate.Valid (p : CheckedProgram) (fn : Clight.Function) (q : Predicate)
    (x : Clight.Ident) (c : NatComparison) (ids : Identifiers) : Prop where
  domain : c.domain = .nat
  distinct : x ≠ q.lit.dst
  dst : (q.lit.dst, object) ∈ fn.parameters ++ fn.variables
  absent : cName "lean_unsigned_to_nat" ∉ (fn.parameters ++ fn.variables).map Prod.fst
  compare : CompareBranch.Valid p fn q.test c ids

/-- Run both the construction of the literal and the comparison. -/
theorem Predicate.execute {i : Closing.Input} {q : Predicate} {c : NatComparison}
    {ids : Identifiers} {x : Clight.Ident} {n : Nat} {v : Value}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    (ok : q.Valid i.program fn x c ids)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    (stable : BinaryTest.Stable c m v n)
    (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (result : fn.returnType = byte)
    (first : Reads i.program rt locals current x v)
    (latest : TempEnvironment (clightModel i.program rt)) :
    Returns i.program rt fn locals m (q.statement x) latest current (q.eval c n).toUInt8 := by
  apply q.lit.execute entry frame first ok.distinct ok.dst ok.absent latest
  intro mem ts active l r
  unfold Predicate.eval
  rw [Tactic.Header.NatCompare.natTest_eq_test, Tactic.Header.NatCompare.natTest_eq_test]
  have small := q.lit.stable m ok.domain
  cases q.left
  · exact Test.finish ok.compare scalar contracts stable small entry active result l r ts
  · exact Test.finish ok.compare scalar contracts small stable entry active result r l ts

end CertiLean.EmitC.CompareBranch
