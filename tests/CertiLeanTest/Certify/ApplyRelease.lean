/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Releases after the last closure application

A projection of a closure's result, as `(g n).1`, compiles to the application, the projection, an
increment of the projected field and a non-persistent decrement of the result. At the
inline-closure header the owned head of such a body takes the increments, object projections and
non-persistent decrements that follow its last application (`Counted.releasesAfterApply`), so the
body validator reads only the rest. A natural literal below `UInt32.size` in that head, as the
argument `5` of `(g 5).1`, joins the owned locals (`ClosureOwnedBodyReady.natural`). Each
definition below is certified there, on the owned closure route; so are the definitions that call
such a body, as the `_redArg` body of a wrapper with an erased parameter (`succW`, `nextW`).
-/

namespace CertiLean.Tactic.ApplyReleaseTests

/-- The first field of a closure's pair result. -/
def fstOf (g : Nat → Nat × Nat) (n : Nat) : Nat :=
  (g n).1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fstOf

/-- The second field, of string type. -/
def sndOf (g : String → String × String) (s : String) : String :=
  (g s).2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sndOf

/-- The projection in one arm of a branch, the releases of the parameters in the other. -/
def armFst (b : Bool) (g : Nat → Nat × Nat) (n : Nat) : Nat :=
  if b then (g n).1 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean armFst

/-- The application at a natural literal: the literal's local joins the owned locals. -/
def fstAt (g : Nat → Nat × Nat) : Nat :=
  (g 5).1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fstAt

/-- The same in one arm of a branch. -/
def applyOneProj (b : Bool) (g : Nat → Nat × Nat) : Nat :=
  if b then (g 5).1 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyOneProj

/-- A structure with a closure field. -/
structure Enum (α : Type) where
  succ? : α → Option α

/-- A wrapper whose `_redArg` body applies the closure field and projects its result. -/
def succW {α : Type} (e : Enum α) (h : ∀ a, (e.succ? a).isSome) (a : α) : α :=
  (e.succ? a).get (h a)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean succW

/-- A class with a closure field. -/
class Next (α : Type) where
  next? : α → Option α

/-- The same through an instance. -/
def nextW {α : Type} [Next α] (a : α) (h : (Next.next? a).isSome) : α :=
  (Next.next? a).get h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextW

end CertiLean.Tactic.ApplyReleaseTests
