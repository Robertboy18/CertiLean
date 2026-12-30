/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Position.Loop
public meta import CertiLean.Contract.Rows.Inline.Utf8Position.Valid
public import CertiLean.Contract.Rows.Inline.Utf8Position.Loop
public import CertiLean.Contract.Rows.Inline.Utf8Position.Valid

/-!
# The previous UTF-8 position

Runtime/object.cpp lines 2543–2559. Zero stays zero. Beyond the end
the result is the requested index minus one. The remaining positions,
including the end itself, use the backwards scan. All tagged indices
are covered. There is no claim on the MPZ path through `lean_nat_sub`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position.Back

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Source.Model (ArrayOp)
open ObjectBody (object size t2 t3 t4)

def search : Statement :=
  .sequence (.setTemp t2 decrement) <|
  .sequence (.setTemp t4 base) <|
  .sequence scan (.return (some (NatWord.boxed current)))

def small : Statement :=
  .ifThenElse NatWord.Shift.isZero
    (.return (some (NatWord.boxed (.constInt 0 signedIntType)))) <|
  .ifThenElse past (.return (some (NatWord.boxed decrement))) search

def code : Code :=
  make .byte "lean_string_utf8_prev"
    (returnCall "lean_nat_sub" [object, object] [position, NatWord.boxed one]) small object

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {locals : LocalEnvironment (clightModel p rt)} {m saved initial : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {block : Block}
    {n : Nat} {s : _root_.String}

theorem search_runs (within : code.In p)
    (frame : FrameMemory p rt locals initial m (vars block n)) (kept : saved.PreservesExistingBlocks m)
    (live : saved.validBlock block) (holds : stringObjectRep.holds saved s (.pointer block Offset.zero))
    (idx : t t2 = some (.long (UInt64.ofNat n))) (fits : n < Source.Model.bound)
    (pos : 0 < n) (inside : n ≤ s.utf8ByteSize) :
    Runs (clightModel p rt) locals object search t m (.returned (.long (taggedWord (prior s n))) m) := by
  have earlier := prior_lt (s := s) pos
  have pred : n - 1 + 1 = n := by omega
  let start := (t.set t2 (.long (UInt64.ofNat (n - 1)))).set t4 (.pointer block (Offset.ofInt 32))
  obtain ⟨final, run, reached⟩ := scan_runs (t := start) frame kept live holds pos inside
    (n - 1) (by omega) (by omega) rfl rfl
  refine .sequence (.setTemp (decrement_value (i := n - 1) (by rw [pred]; exact idx))) <|
    .sequence (.setTemp (read_in_frame frame kept (base_value within))) <|
    .sequence run <| .returnSome (v := Value.long (taggedWord (prior s n))) ?_ rfl
  exact read_in_frame frame kept (boxed_value rfl (Nat.lt_trans earlier fits) (.temporary reached))

theorem small_runs (within : code.In p)
    (frame : FrameMemory p rt locals initial m (vars block n)) (kept : saved.PreservesExistingBlocks m)
    (live : saved.validBlock block) (holds : stringObjectRep.holds saved s (.pointer block Offset.zero))
    (idx : t t2 = some (.long (UInt64.ofNat n)))
    (word : t t3 = some (.long (UInt64.ofNat s.utf8ByteSize))) (fits : n < Source.Model.bound) :
    Runs (clightModel p rt) locals object small t m (.returned (.long (taggedWord (prior s n))) m) := by
  have test := NatWord.Shift.test_zero (locals := locals) (mem := m) idx
  have same : UInt64.ofNat n = 0 ↔ n = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fits (by decide))]
    rfl
  rw [decide_eq_decide.mpr same] at test
  refine .ifThenElse (decision := decide (n = 0)) test (by cases decide (n = 0) <;> rfl) ?_
  by_cases nil : n = 0
  · subst n
    rw [show prior s 0 = 0 from congrArg String.Pos.Raw.byteIdx (String.Pos.Raw.prev_zero s)]
    exact .returnSome (v := Value.long (taggedWord 0))
      (.cast (.binary (.binary (.cast .constInt rfl) .constInt rfl) .constInt rfl) rfl) rfl
  rw [decide_eq_false nil]
  have pos := Nat.pos_of_ne_zero nil
  have endFits : s.utf8ByteSize < 2 ^ 64 := by have := (ObjectBody.size_load holds).2; omega
  refine .ifThenElse (decision := decide (s.utf8ByteSize < n))
    (read_in_frame frame kept (past_value idx word fits endFits))
    (by cases decide (s.utf8ByteSize < n) <;> rfl) ?_
  by_cases beyond : s.utf8ByteSize < n
  · rw [decide_eq_true beyond, prior_past beyond]
    have pred : n - 1 + 1 = n := by omega
    have dec : HasValue p rt saved (vars block n) t decrement (.long (UInt64.ofNat (n - 1))) :=
      .binary (.temporary (show t t2 = some (.long (UInt64.ofNat (n - 1 + 1))) by rw [pred]; exact idx))
        (.int _ _) (ObjectBody.size_sub _)
    exact .returnSome (read_in_frame frame kept (boxed_value rfl (by omega) dec)) rfl
  · rw [decide_eq_false beyond]
    exact search_runs within frame kept live holds idx fits pos (Nat.le_of_not_gt beyond)

/-- The loop runs from the Clight entry frame and frees its local blocks
at return. The result is a tagged raw position. -/
theorem run (within : code.In p) (live : saved.validBlock block)
    (holds : stringObjectRep.holds saved s (.pointer block Offset.zero))
    (fits : n < Source.Model.bound) :
    Reads p rt saved code.function (args block n) (.long (taggedWord (prior s n))) := by
  have typed : ∀ par ∈ code.function.parameters, ByValueType par.2 := by
    intro par member
    simp only [code, make, params, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> constructor
  refine reads_of_runs (by decide +kernel) typed rfl ?_
  intro initial locals t m entry kept
  have frame : FrameMemory p rt locals initial m (vars block n) :=
    FrameMemory.ofFunctionEntry (var := declaredParameterValue? code.function.parameters
      (args block n)) entry typed ⟨fun _ => rfl, fun _ => rfl, trivial⟩
      member_of_declaredParameterValue?
  exact ⟨m, .ifThenElse (decision := false)
    (.unary (read_in_frame frame kept scalar_value) rfl) rfl <|
    .sequence (.setTemp (NatWord.unboxed_eval rfl (read_in_frame frame kept position_value) fits)) <|
    .sequence (.setTemp (read_in_frame frame kept (length_value within live holds))) <|
    small_runs within frame kept live holds rfl rfl fits⟩

def step : Step := onString (fun _ _ => True) (fun text n => .tagged (prior text n))

theorem within : step.Within (.calls String.Pos.Raw.prev) := by
  rintro _ _ _ _ _ ⟨text, _, n, rfl, rep, small, _, rfl, rfl⟩
  exact ⟨text, _, _, rfl, rep, ⟨n⟩, _, [], rfl, Or.inl rfl, rfl,
    Source.Model.NatRep.small (Contract.StringPosition.prev_lt small)⟩

theorem of_table : Step.Within (ArrayOp.table.Step .utf8Prev) step := by
  rintro _ _ _ _ _ ⟨a, o, _, _, _, _, text, n, rfl, found, payload, rfl, fits, _, rfl, rfl⟩
  exact ⟨text, _, n, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, fits, trivial, rfl, rfl⟩

/-- Every tagged raw byte index, with no validity premise. -/
@[inline_row _root_.String.Pos.Raw.prev]
theorem refines : Refines (.of (.calls String.Pos.Raw.prev) step within) Objects code :=
  onString_refines (answer := fun s n => .long (taggedWord (prior s n)))
    ⟨by decide +kernel, by decide +kernel, by simp [code, make]⟩ rfl trivial (by passes)
    (fun within live holds small _ => run within live holds small)
    (fun _ _ _ fits _ => ⟨.tagged _ (Contract.StringPosition.prev_lt fits), trivial⟩)

set_option linter.deprecated false in
/-- The deprecated spelling uses exactly the same computation. -/
@[inline_row _root_.String.prev]
theorem old_refines : Refines (.of (.calls String.prev) step within) Objects code :=
  refines

end CertiLean.Tactic.Header.Inline.Utf8Position.Back
