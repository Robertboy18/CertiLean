/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Pack.Source

/-!
# The two contracts of a call handler of a publication stage

`Pack.Sound` asks a handler to answer for frames with no scalar local, `Pack.SoundWith true` also for
frames with scalar locals. `reader` meets the first and not the second, for every program, so theorems
that assume `Sound` apply to more handlers. `run?_eq` shows, for every handler and all code, that
`Pack.run?` is the evaluator that has no case for scalar locals.
-/

namespace CertiLeanTest.PublicationHandler

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd.Closing CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Source.Ownership.Invariant

variable {P : List (Decl .impure)} {stored : Name → Option Value} {names : List Name}
  {value : Name → Value}

/-- The local that `reader` reads. -/
def cell : FVarId := ⟨`cell⟩

/-- Answer only when `cell` holds a scalar, with that scalar. -/
def reader : Pack.Handler := fun _ _ s =>
  match s.read cell with
  | some (.scalar c) => some (s, .scalar c)
  | _ => none

/-- In a frame with no scalar local `reader` never answers. -/
theorem reader_sound : Pack.Sound P stored names value reader := by
  intro _ s _ _ _ _ f _ eq
  unfold reader at eq
  split at eq
  · rename_i c read
    exact (f.locals _ _ read).elim
  · contradiction

/-- With a scalar in `cell` it answers with a value that is no present object. -/
theorem reader_not_soundWith : ¬ Pack.SoundWith true P stored [] value reader := by
  intro sound
  have start : Pack.Frame 0 [] value State.empty :=
    .mk ⟨Nat.le_refl 0, (fun _ _ h => nomatch h), fun _ _ h => nomatch h⟩ (fun _ h => nomatch h)
      fun _ _ h => nomatch h
  have answer : reader `f [] (State.empty.write cell (.scalar (.uint8 0))) =
      some (State.empty.write cell (.scalar (.uint8 0)), .scalar (.uint8 0)) := by
    simp [reader, State.read_write]
  exact (sound (fun off => by contradiction) (Pack.WordFrame.word start cell (.uint8 0))
    (vs := []) (fun _ h => nomatch h) answer).2.2.1

/-- The evaluation of a let value, with no case for scalar locals. -/
def evaluate (call : Pack.Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    LetValue .impure → Option (State × Value)
  | .ctor info args =>
    (CertiLean.Source.Readback.evalArgs? (Pack.machine P stored) s args.toList).map
      (s.constructorAllocation info)
  | .fap n args =>
    if n ∈ names ∧ args.toList = [] then some (s, value n)
    else (CertiLean.Source.Readback.evalArgs? (Pack.machine P stored) s args.toList).bind fun vs => call n vs s
  | .lit (.nat n) =>
    if n < smallNatBound CertiLean.RuntimeLimits.lean64 then some (s, .tagged n) else none
  | .erased => some (s, Value.erased)
  | _ => none

/-- The evaluation of a body of lets and persistent increments, with no case for scalar locals. -/
def run? (call : Pack.Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    Code .impure → Option (State × Address)
  | .let d k =>
    match evaluate call P stored names value s d.value with
    | some (t, v) => run? call P stored names value (t.write d.fvarId v) k
    | none => none
  | .inc x _ _ true k =>
    if (s.read x).isSome then run? call P stored names value s k else none
  | .return x =>
    match s.read x with
    | some (.heap a) => some (s, a)
    | _ => none
  | _ => none

/-- `Pack.evaluate` has no case for scalar locals. -/
theorem evaluate_eq (call : Pack.Handler) (s : State) (rhs : LetValue .impure) :
    Pack.evaluate call P stored names value s rhs = evaluate call P stored names value s rhs := by
  unfold Pack.evaluate Pack.evaluateWith evaluate
  split <;> simp only [Pack.objects_nil, ite_true]

/-- A run without scalar locals does not use the record of the last constructor. -/
theorem runWith?_eq (call : Pack.Handler) (s : State) (code : Code .impure) (own : Pack.Fresh?) :
    Pack.runWith? false call P stored names value s code [] own = run? call P stored names value s code := by
  unfold Pack.runWith?
  cases code with
  | «let» d k =>
    have step := evaluate_eq (P := P) (stored := stored) (names := names) (value := value) call s d.value
    unfold Pack.evaluate at step
    simp only [Pack.valueWith?, run?, Pack.Words.find, step]
    cases evaluate call P stored names value s d.value with
    | none => rfl
    | some r => exact runWith?_eq call _ k _
  | inc x n check persistent k =>
    cases persistent
    · simp [Pack.valueWith?, run?]
    · simp only [Pack.valueWith?, run?]
      split
      · exact runWith?_eq call s k own
      · rfl
  | sset => simp [Pack.valueWith?, run?, Pack.Words.find]
  | «return» x =>
    rw [Pack.valueWith?, run?]
    cases s.read x with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => simp [Pack.valueWith?, run?]
termination_by structural code

/-- `Pack.run?` has no case for scalar locals. -/
theorem run?_eq (call : Pack.Handler) (s : State) (code : Code .impure) :
    Pack.run? call P stored names value s code = run? call P stored names value s code :=
  runWith?_eq call s code none

/-- info: 'CertiLeanTest.PublicationHandler.run?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run?_eq

end CertiLeanTest.PublicationHandler
