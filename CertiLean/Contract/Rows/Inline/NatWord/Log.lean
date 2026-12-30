/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.NatWord.Unary
public import CertiLean.Contract.Rows.Inline.NatWord.Unary
public import CertiLean.Simulation.Rows.Log2

/-!
# The scalar branch of `lean_nat_log2`

The local `unsigned` counter and `size_t` residual are Clight temporaries.
The loop runs in the concrete model, counting divisions of the residual by
two. The claim stops at the largest tagged input. The alternative branch
stands for the C++ member call on the MPZ payload and has no contract here.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatWord.Logarithm

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object sizeTemp size t1 t2 t3)

local notation "cName" => LP64ClightContext.sourceIdentifier

def count : Expr := .tempVariable t2 uint32Type

def test : Expr := .binary .greaterEqual (sizeTemp t3) (.constInt 2 signedIntType) signedIntType

def halve : Statement :=
  .sequence (.setTemp t2 (.cast (.binary .add count one uint32Type) uint32Type))
    (.setTemp t3 (.cast (.binary .div (sizeTemp t3) (.constInt 2 signedIntType) size) size))

def loop : Statement :=
  .loop (.sequence (.ifThenElse test .skip .break) halve) .skip

def smallBody : Statement :=
  .sequence (.setTemp t2 (.cast (.constInt 0 signedIntType) uint32Type)) <|
  .sequence (.setTemp t3 (unboxed parameter)) <|
  .sequence loop (.return (some (boxed (.cast count size))))

/-- Lean 4.37.0, runtime/object.cpp:1708–1721. -/
def function : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object)]
  variables := []
  temporaries := [(t1, size), (t2, uint32Type), (t3, size)]
  body := .ifThenElse (scalar parameter) smallBody
    (.sequence (largeCall "mpz::log2") (.return (some (boxed (.tempVariable t1 size)))))

def code : Code where
  symbol := "lean_nat_log2"
  function := function

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {mem : Memory.State}

/-- Each iteration increments the 32-bit counter and halves the full
64-bit residual. A residual of zero or one exits without incrementing. -/
theorem count_loop {temps : TempEnvironment (clightModel p rt)} (n : UInt64) (r : UInt32)
    (h : temps t3 = some (.long n)) (g : temps t2 = some (.int r)) :
    ∃ next, Runs (clightModel p rt) locals object loop temps mem (.normal next mem) ∧
      next t2 = some (.int (Contract.NatCall.log2Loop n r)) := by
  obtain ⟨c, hc, hb⟩ := UIntType.probe_ge_fixed (program := p) (runtime := rt)
    .uint64 (by decide) n mem
  have guard : EvalExpr (clightModel p rt) locals temps mem test c :=
    .binary (.temp h) .constInt hc
  change _ = some (decide (2 ≤ n.toNat)) at hb
  rw [Contract.NatCall.log2Loop]
  split
  · rename_i more
    obtain ⟨s, hs, hcs⟩ := UIntType.probe_add_fixed (program := p) (runtime := rt)
      .uint32 (by decide) r mem
    obtain ⟨d, hd, hcd⟩ := UIntType.probe_div_fixed (program := p) (runtime := rt)
      .uint64 (by decide) n mem
    let first := temps.set t2 (.int (r + 1))
    let last := first.set t3 (.long (n / 2))
    have run : Runs (clightModel p rt) locals object halve temps mem (.normal last mem) :=
      .sequence (.setTemp (.cast (.binary (.temp g) .constInt hs) hcs))
        (.setTemp (.cast (.binary (.temp (show first t3 = some (.long n) from h))
          .constInt hd) hcd))
    obtain ⟨next, rest, out⟩ := count_loop (temps := last) (n / 2) (r + 1) rfl rfl
    rw [decide_eq_true more] at hb
    exact ⟨next, .loopNext (.sequence (.ifThenElse guard hb .skip) run)
      (Or.inl rfl) .skip rest, out⟩
  · rename_i done
    rw [decide_eq_false done] at hb
    exact ⟨temps, .loopBreak (.sequenceBreak (.ifThenElse guard hb .break)), g⟩
termination_by n.toNat
decreasing_by
  rw [UInt64.toNat_div]
  exact Nat.log2_terminates _ (by assumption)

/-- The C counter is bounded by 62, including the input zero. -/
theorem short {n : Nat} (small : n < Source.Model.bound) : n.log2 < 63 := by
  by_cases z : n = 0
  · rw [z]; decide
  exact (Nat.log2_lt z).mpr small

/-- Execution of `lean_nat_log2` for every natural representable by a tag. -/
theorem computes {n : Nat} (small : n < Source.Model.bound) :
    Computes p rt function [.long (taggedWord n)] (.long (taggedWord n.log2)) := by
  refine computes_of_runs (List.pairwise_singleton _ _) ?_ rfl ?_
  · intro param member
    obtain rfl := List.mem_singleton.mp member
    constructor
  intro initial locals temps mem entry
  have read := argument (n := n) (id := cName "a") entry (.head _ _) temps
  let first := temps.set t2 (.int 0)
  let start := first.set t3 (.long (UInt64.ofNat n))
  obtain ⟨next, run, out⟩ := count_loop (locals := locals) (mem := mem)
    (temps := start) (UInt64.ofNat n) 0 rfl rfl
  let r := Contract.NatCall.log2Loop (UInt64.ofNat n) 0
  have smallWord : (UInt64.ofNat n).toNat = n :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))
  have room := short small
  have result : r.toUInt64.toNat = n.log2 := by
    rw [UInt32.toNat_toUInt64, Contract.NatCall.log2Loop_count _ _
      (by rw [smallWord, UInt32.toNat_zero]; omega), smallWord, UInt32.toNat_zero, Nat.zero_add]
  have endRead : EvalExpr (clightModel p rt) locals next mem (.cast count size)
      (.long r.toUInt64) := .cast (.temp out) rfl
  refine ⟨mem, .ifThenElse (decision := true) (scalar_eval rfl read) rfl ?_⟩
  have v := argument (n := n) (id := cName "a") entry (.head _ _) first
  have ret := boxed_eval rfl endRead
  rw [result] at ret
  have startCounter : Runs (clightModel p rt) locals object
      (.setTemp t2 (.cast (.constInt 0 signedIntType) uint32Type)) temps mem (.normal first mem) :=
    .setTemp (.cast .constInt rfl)
  exact .sequence startCounter
    (.sequence (.setTemp (unboxed_eval rfl v small))
      (.sequence run (.returnSome ret rfl)))

def step : Step := immediate fun n => .tagged n.log2

theorem within : step.Within (.calls Nat.log2) := by
  rintro _ _ _ _ _ ⟨n, rfl, small, rfl, rfl⟩
  exact ⟨n, _, [], rfl, Or.inl rfl, rfl, Or.inl ⟨Nat.lt_trans (short small) (by decide), rfl⟩⟩

/-- `Nat.log2` for every tagged input, including zero. -/
@[inline_row Nat.log2]
theorem refines : Refines (.of (.calls Nat.log2) step within) Untied code :=
  onImmediate (answer := fun n => .long (taggedWord n.log2))
    ⟨by decide +kernel, by decide +kernel, by simp [code]⟩ rfl (by passes)
    computes (fun _ _ small => ⟨.tagged _ (Nat.lt_trans (short small) (by decide)), trivial⟩)

end CertiLean.Tactic.Header.Inline.NatWord.Logarithm
