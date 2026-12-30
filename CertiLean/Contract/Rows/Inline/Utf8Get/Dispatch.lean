/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Fetch

/-!
# Short-circuit selection of a UTF-8 decoding branch

Each failed mask falls through to the next statement. Each successful
mask places that same remainder on the pending continuation stack.
The height of this stack never depends on the string length.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement)
open CertiLean.Runtime.Header.Inline
open ObjectBody (t1 t5 t6 t7 t8)
open Utf8Position

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader}
    {mode : Mode} {block : Block} {s : _root_.String} {n : Nat} {r : UInt32}

theorem attempt_runs {b mask pattern : UInt8} {body rest : Statement}
    (read : t t5 = some (.int b.toUInt32))
    (hit : b &&& mask = pattern →
      BodyUpdates p rt mode.code.function m (.int r) body [rest] m v t)
    (miss : b &&& mask ≠ pattern →
      BodyUpdates p rt mode.code.function m (.int r) rest [] m v t) :
    BodyUpdates p rt mode.code.function m (.int r) (attempt mask pattern body rest) [] m v t := by
  refine .sequence <| .ifThenElse (decide (b &&& mask = pattern))
    (Input.unsigned.test_value mask pattern read)
    (fun _ => by cases decide (b &&& mask = pattern) <;> rfl) ?_
  by_cases h : b &&& mask = pattern
  · rw [decide_eq_true h]
    exact hit h
  · rw [decide_eq_false h]
    exact .next (miss h)

/-- The actual order of the four conditional blocks of the decoder. -/
theorem test_runs {b : UInt8} (read : t t5 = some (.int b.toUInt32))
    (one : width b = some 1 → BodyUpdates p rt mode.code.function m (.int r)
      (.sequence (.setTemp t1 (temp t5)) ok) [mode.second] m v t)
    (two : width b = some 2 → BodyUpdates p rt mode.code.function m (.int r)
      (bounded 1 (fetch t6 1 result₂)) [mode.third] m v t)
    (three : width b = some 3 → BodyUpdates p rt mode.code.function m (.int r)
      (bounded 2 (fetch t6 1 (fetch t7 2 result₃))) [mode.last] m v t)
    (four : width b = some 4 → BodyUpdates p rt mode.code.function m (.int r)
      (bounded 3 (fetch t6 1 (fetch t7 2 (fetch t8 3 result₄)))) [mode.failure] m v t)
    (other : width b = none →
      BodyUpdates p rt mode.code.function m (.int r) mode.failure [] m v t) :
    BodyUpdates p rt mode.code.function m (.int r) mode.tests [] m v t := by
  refine attempt_runs read (fun first => one (by simp [width, first])) (fun h₁ => ?_)
  refine attempt_runs read (fun second => two (by simp [width, h₁, second])) (fun h₂ => ?_)
  refine attempt_runs read (fun third => three (by simp [width, h₁, h₂, third])) (fun h₃ => ?_)
  exact attempt_runs read (fun fourth => four (by simp [width, h₁, h₂, h₃, fourth]))
    (fun h₄ => other (by simp [width, h₁, h₂, h₃, h₄]))

/-- A decoded character follows its own path before any failure handler. -/
theorem AtByte.success (buf : AtByte m block s n t)
    (decoded : Payload s.toByteArray n buf.inside r) :
    BodyUpdates p rt mode.code.function m (.int r) mode.tests [] m v t := by
  cases decoded with
  | ascii lead =>
    refine test_runs buf.first ?_ ?_ ?_ ?_ ?_ <;> intro h <;> rw [lead] at h <;> try contradiction
    exact .sequence <| .setTemp (.temporary buf.first) <| .next (done rfl)
  | pair lead last low =>
    refine test_runs buf.first ?_ ?_ ?_ ?_ ?_ <;> intro h <;> rw [lead] at h <;> try contradiction
    exact buf.two last low
  | triple lead last low scalar =>
    refine test_runs buf.first ?_ ?_ ?_ ?_ ?_ <;> intro h <;> rw [lead] at h <;> try contradiction
    exact buf.three last low scalar
  | quad lead last low high =>
    refine test_runs buf.first ?_ ?_ ?_ ?_ ?_ <;> intro h <;> rw [lead] at h <;> try contradiction
    exact buf.four last low high

/-- On a continuation byte all tests fail and the chosen handler runs. -/
theorem AtByte.invalid_of (buf : AtByte m block s n t)
    (bad : ¬ (⟨n⟩ : _root_.String.Pos.Raw).IsValid s)
    (handler : BodyUpdates p rt mode.code.function m (.int r) mode.failure [] m v t) :
    BodyUpdates p rt mode.code.function m (.int r) mode.tests [] m v t := by
  have inside := buf.inside
  have notFirst : ¬ s.toByteArray[n].IsUTF8FirstByte := fun first =>
    bad (String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr (.inr ⟨inside, first⟩))
  have miss := recognized s.toByteArray[n]
  rw [decide_eq_false notFirst] at miss
  have none : width s.toByteArray[n] = Option.none := by
    cases h : width s.toByteArray[n] with
    | none => rfl
    | some k => simp [h] at miss
  refine test_runs buf.first ?_ ?_ ?_ ?_ ?_ <;> intro h <;> rw [none] at h <;> try contradiction
  exact handler

/-- On a continuation byte all tests fail, and plain get returns 'A'. -/
theorem AtByte.invalid (buf : AtByte m block s n t)
    (bad : ¬ (⟨n⟩ : _root_.String.Pos.Raw).IsValid s) :
    BodyUpdates p rt Mode.get.code.function m (.int 65) Mode.get.tests [] m v t := by
  exact buf.invalid_of bad (.return (.int _ _) (fun _ => rfl))

end CertiLean.Tactic.Header.Inline.Utf8Get
