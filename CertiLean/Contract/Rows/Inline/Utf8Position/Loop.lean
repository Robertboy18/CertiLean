/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Position.Prior
public import CertiLean.Contract.Rows.Inline.Utf8Position.Advance
public import CertiLean.Contract.Rows.Inline.ByteHash.Reads

/-!
# Backwards scanning of a UTF-8 buffer

The loop in runtime/object.cpp lines 2551–2558 is entered immediately
before the requested position. It stops at the first leading byte.
Each preceding test that fails leaves the index strictly positive, so
the unsigned decrement never wraps. No byte after the text or before
its first byte is accessed.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (object size t2 t4 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {locals : LocalEnvironment (clightModel p rt)} {m saved initial : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader} {block : Block}
    {n : Nat} {s : _root_.String}

/-- Apply a read in the local frame of a loop. Only the temporaries
change as the loop advances. -/
theorem read_in_frame {e : Expr} {x : Value}
    (frame : FrameMemory p rt locals initial m v) (kept : saved.PreservesExistingBlocks m)
    (read : HasValue p rt saved v t e x) : EvalExpr (clightModel p rt) locals t m e x :=
  value?_sound (frame.evalVar t) e (read m kept)

namespace Back

def decrement : Expr := .binary .sub current (.constInt 1 signedIntType) size

def check : Statement :=
  Input.byte.select (fun _ => .break) (.setTemp t2 decrement)

def body : Statement := .sequence (.setTemp t5 byteAt) check
def scan : Statement := .loop body .skip

/-- One comparison of the loop test. -/
theorem choose {mask pattern b : UInt8} {yes no : Statement} {out : LoopOutcome (clightModel p rt)}
    (frame : FrameMemory p rt locals initial m v) (kept : saved.PreservesExistingBlocks m)
    (read : t t5 = some (.int b.toUInt32))
    (hit : b &&& mask = pattern → Runs (clightModel p rt) locals object yes t m out)
    (miss : b &&& mask ≠ pattern → Runs (clightModel p rt) locals object no t m out) :
    Runs (clightModel p rt) locals object
      (.ifThenElse (Input.byte.test mask pattern) yes no) t m out := by
  refine .ifThenElse (decision := decide (b &&& mask = pattern))
    (read_in_frame frame kept (Input.byte.test_value mask pattern read))
    (by cases decide (b &&& mask = pattern) <;> rfl) ?_
  by_cases h : b &&& mask = pattern
  · rw [decide_eq_true h]
    exact hit h
  · rw [decide_eq_false h]
    exact miss h

theorem decrement_value {i : Nat} (idx : t t2 = some (.long (UInt64.ofNat (i + 1)))) :
    EvalExpr (clightModel p rt) locals t m decrement (.long (UInt64.ofNat i)) :=
  .binary (.temp idx) .constInt (ObjectBody.size_sub _ _)

/-- Exact stop offset of the backwards loop on any part of the last
character crossed, even when the requested position bisects it. -/
theorem scan_runs {t : TempEnvironment (clightModel p rt)}
    (frame : FrameMemory p rt locals initial m v)
    (kept : saved.PreservesExistingBlocks m)
    (live : saved.validBlock block)
    (holds : stringObjectRep.holds saved s (.pointer block Offset.zero))
    (pos : 0 < n) (inside : n ≤ s.utf8ByteSize) (i : Nat)
    (after : prior s n ≤ i) (before : i < n)
    (idx : t t2 = some (.long (UInt64.ofNat i)))
    (addr : t t4 = some (.pointer block (Offset.ofInt 32))) :
    ∃ final, Runs (clightModel p rt) locals object scan t m (.normal final m) ∧
      final t2 = some (.long (UInt64.ofNat (prior s n))) := by
  have valid : i < s.toByteArray.size := Nat.lt_of_lt_of_le before inside
  let b := s.toByteArray[i]
  let tested := t.set t5 (.int b.toUInt32)
  have read : EvalExpr (clightModel p rt) locals t m byteAt (.int b.toUInt32) :=
    read_in_frame frame kept (byte_value addr idx live holds valid)
  have lead : (width b).isSome = decide (i = prior s n) := prior_first pos inside after before
  by_cases eq : i = prior s n
  · rw [decide_eq_true eq] at lead
    refine ⟨tested, .loopBreak (.sequence (.setTemp read) ?_), ?_⟩
    · refine Input.byte.select_cases (b := b)
        (P := fun st => Runs (clightModel p rt) locals object st tested m (.break tested m))
        (fun _ _ _ _ => choose frame kept (b := b) rfl)
        (fun _ _ => .break) (fun missing => ?_)
      simp [missing] at lead
    · rw [← eq]
      exact idx
  · rw [decide_eq_false eq] at lead
    let next := tested.set t2 (.long (UInt64.ofNat (i - 1)))
    have step : Runs (clightModel p rt) locals object check tested m (.normal next m) := by
      refine Input.byte.select_cases (b := b)
        (P := fun st => Runs (clightModel p rt) locals object st tested m (.normal next m))
        (fun _ _ _ _ => choose frame kept (b := b) rfl) ?_ ?_
      · intro k found
        simp [found] at lead
      · intro _
        have prev : i - 1 + 1 = i := by omega
        exact .setTemp (decrement_value (i := i - 1) (by rw [prev]; exact idx))
    obtain ⟨final, run, reached⟩ := scan_runs (t := next) frame kept live holds pos inside
      (i - 1) (by omega) (by omega) rfl addr
    exact ⟨final, .loopNext (.sequence (.setTemp read) step) (.inl rfl) .skip run, reached⟩
termination_by i

end Back

end CertiLean.Tactic.Header.Inline.Utf8Position
