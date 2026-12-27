/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Model

/-!
# The source run of the byte-tag body

The body `let saved := box input; let result := getObjTagNat ◾ saved; dec saved; return result`
boxes a `UInt8` parameter, reads the tag of the box with `getObjTagNat`, releases the box with a
checked `dec` and returns the tag. `EndToEnd.ByteIndex` uses it as its source side.

* `ByteTagSound primitives`: boxing a `UInt8` gives `.tagged byte.toNat` and `getObjTagNat` on
  that value returns it, and these two steps and the checked `dec` of that value keep the state.
  It constrains the outcomes of these steps only, not their existence.
* `prims_byteTagSound`: the primitives `prims`, with any `partialApply`, satisfy it.
* `exec_byteTag_only`: under `ByteTagSound`, when `input` reads `.scalar (.uint8 byte)`, every run
  of the body under any join environment returns `.tagged byte.toNat` in the state with the two
  writes of `saved` and `result`, also when the two names coincide.
* `exec_byteTag_iff`: for `prims` with any `partialApply`, the body has a run and this is its only
  outcome.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean Compiler.LCNF CertiLean.Runtime

private theorem box_byte_inv {order type byte state final value}
    (boxing : BoxEvaluation order type (.scalar (.uint8 byte)) state final value) :
    final = state ∧ value = .tagged byte.toNat := by
  cases boxing
  exact ⟨rfl, rfl⟩

private theorem checked_release_inv {payload state final}
    (release : ReferenceDecrement (.tagged payload) 1 true false none state final) :
    final = state := by cases release; rfl

/-- Soundness of just the three primitive steps in the byte-index body. Existence is separate. -/
structure ByteTagSound (primitives : Primitives) : Prop where
  box {byte : UInt8} {state final value} :
    primitives.box ImpureType.uint8 (.scalar (.uint8 byte)) state final value →
      final = state ∧ value = .tagged byte.toNat
  tag {byte : UInt8} {state final value} :
    primitives.call ``getObjTagNat [.erased, .tagged byte.toNat] state final value →
      final = state ∧ value = .tagged byte.toNat
  release {byte : UInt8} {state final} :
    primitives.decrement (.tagged byte.toNat) 1 true false none state final → final = state

private theorem byte_tag_call (byte : UInt8) (state : State) :
    Prim ``getObjTagNat [.erased, .tagged byte.toNat] state state (.tagged byte.toNat) := by
  apply Prim.objTagNat
  have fits : byte.toNat < UInt32.size := Nat.lt_trans byte.toNat_lt_size (by decide)
  simp [objectTag?, fits]

/-- The primitives `prims`, with any `partialApply`, satisfy `ByteTagSound`: their boxing of a
`UInt8`, their `getObjTagNat` on the tagged byte and their checked `dec` of it have the outcomes
that it requires. -/
theorem prims_byteTagSound (partialApply : Name → List Value → State → State → Value → Prop) :
    ByteTagSound { prims with partialApply } where
  box step := box_byte_inv step
  tag step := Prim.det _ _ _ _ _ _ _ step (byte_tag_call _ _)
  release step := checked_release_inv step

/-- A run cannot produce another result, even when the two local names coincide. -/
theorem exec_byteTag_only {primitives : Primitives} (sound : ByteTagSound primitives)
    {input : FVarId} {saved result : LetDecl .impure} {byte : UInt8} {state : State}
    (inputRead : state.read input = some (.scalar (.uint8 byte)))
    (box : saved.value = .box ImpureType.uint8 input)
    (call : result.value = .fap ``getObjTagNat #[.erased, .fvar saved.fvarId])
    {joins : JoinEnv} {outcome : ExecResult (Runtime.model primitives)}
    (execution : Exec (Runtime.model primitives) joins state
      (.let saved (.let result (.dec saved.fvarId 1 true false none (.return result.fvarId)))) outcome) :
    outcome = .returned (.tagged byte.toNat)
      ((state.write saved.fvarId (.tagged byte.toNat)).write result.fvarId (.tagged byte.toNat)) := by
  let runtime := Runtime.model primitives
  let tagged := Value.tagged byte.toNat
  let afterBox := state.write saved.fvarId tagged
  let final := afterBox.write result.fvarId tagged
  have args : EvalArgs runtime afterBox [.erased, .fvar saved.fvarId] [.erased, tagged] :=
    .cons .erased (.cons (.fvar (read_write_same ..)) .nil)
  have savedRead : final.read saved.fvarId = some tagged := by
    simp [final, afterBox, State.read_write]
  obtain ⟨_, _, boxed, next⟩ := (Exec.let_iff ..).1 execution
  rw [box] at boxed
  obtain ⟨_, read, boxing⟩ := (EvalLet.box_iff ..).1 boxed
  obtain rfl := Option.some.inj (read.symm.trans inputRead)
  obtain ⟨rfl, rfl⟩ := sound.box boxing
  obtain ⟨_, _, evaluated, next⟩ := (Exec.let_iff ..).1 next
  rw [call] at evaluated
  obtain ⟨_, actual, called⟩ := evalLet_fap_inv evaluated
  obtain rfl := actual.values_eq args
  obtain ⟨rfl, rfl⟩ := sound.tag (byte := byte) called
  obtain ⟨_, _, read, dec, returned⟩ := (Exec.decrement_iff ..).1 next
  obtain rfl := Option.some.inj (read.symm.trans savedRead)
  obtain rfl := sound.release (byte := byte) dec
  obtain ⟨_, read, eq⟩ := (Exec.return_iff ..).1 returned
  obtain rfl := Option.some.inj (read.symm.trans (read_write_same ..))
  exact eq

/-- The concrete body executes. Only the two local writes change the state. -/
theorem exec_byteTag_iff (partialApply : Name → List Value → State → State → Value → Prop)
    {input : FVarId} {saved result : LetDecl .impure} {byte : UInt8} {state : State}
    (inputRead : state.read input = some (.scalar (.uint8 byte)))
    (box : saved.value = .box ImpureType.uint8 input)
    (call : result.value = .fap ``getObjTagNat #[.erased, .fvar saved.fvarId])
    (joins : JoinEnv) (outcome : ExecResult (Runtime.model { prims with partialApply })) :
    Exec (Runtime.model { prims with partialApply }) joins state
      (.let saved (.let result (.dec saved.fvarId 1 true false none (.return result.fvarId)))) outcome ↔
    outcome = .returned (.tagged byte.toNat)
      ((state.write saved.fvarId (.tagged byte.toNat)).write result.fvarId (.tagged byte.toNat)) := by
  let runtime := Runtime.model { prims with partialApply }
  let tagged := Value.tagged byte.toNat
  let afterBox := state.write saved.fvarId tagged
  let final := afterBox.write result.fvarId tagged
  constructor
  · exact exec_byteTag_only (prims_byteTagSound partialApply) inputRead box call
  · rintro rfl
    apply Exec.letStep (state' := state) (value := tagged)
    · rw [box]; exact .box inputRead BoxEvaluation.uint8
    apply Exec.letStep (state' := afterBox) (value := tagged)
    · rw [call]
      exact .fullApply (.cons .erased (.cons (.fvar (read_write_same ..)) .nil)) (byte_tag_call ..)
    have savedRead : final.read saved.fvarId = some tagged := by
      simp [final, afterBox, State.read_write]
    exact .decrement savedRead (.taggedChecked _ _ rfl _) (.return (read_write_same ..))

end CertiLean.Source.Model
