/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import Init.Data.Order.PackageFactories

/-!
# Reset blocks that build constructors before the reuse switch

Lean 4.35 compiles a structure update whose new field is a constructor built from the fields of an
old field, as `convert` below (`⟨⟨s.inner.a, s.inner.c⟩, s.tag⟩`), to a reset block whose body
takes the fields of the old inner object, releases it, builds the new inner constructor and then
stores it into the reset cell: `jp resetjp _x isShared := (let a := oproj[0] inner; inc a; ...;
dec inner; let p := ctor_0[Pair.mk] a c; jp reusejp z := return z; cases isShared | false =>
oset _x [0] := p; goto reusejp _x | true => let c := ctor_0[Out.mk] p tag; goto reusejp c)`.
The constructor `let` comes after the increments and the release, so it is not at the head of the
body (`resetLets`); `resetHeldSteps` takes it (`ResetHeldReady.constructor`: a constructor of
object fields built from owned locals consumes them and makes the new local owned), so the block is
the constructor `CoveredJoinsReadyWith.resetReuseHeld`.

certify takes `convert` by the covered route with reset blocks; the step is
`countedReferenceConstructorLetRecursiveWith` with `ResetReuseEntryHeldCells.constructorLet`, which
hold for every program, and `convert` is one example of them. `Std.LinearOrderPackage.ofOrd` from
Lean's library has the same shape with two constructors built in a row. A structure update whose
new inner constructor holds a value computed by a call, as `relabel` below, is still rejected.
-/

namespace CertiLeanTest.Heap.ResetHeldConstructor

/-- Three names. -/
structure Triple where
  /-- The first name. -/
  a : String
  /-- The second name. -/
  b : String
  /-- The third name. -/
  c : String

/-- Three names and a tag. -/
structure Source where
  /-- The names. -/
  inner : Triple
  /-- The tag. -/
  tag : String

/-- Two names. -/
structure Pair where
  /-- The first name. -/
  x : String
  /-- The second name. -/
  y : String

/-- Two names and a tag. -/
structure Target where
  /-- The names. -/
  pair : Pair
  /-- The tag. -/
  tag : String

/-- The first and the third name of `s`, with its tag. -/
def convert (s : Source) : Target := ⟨⟨s.inner.a, s.inner.c⟩, s.tag⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean convert

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.LinearOrderPackage.ofOrd

/-- The first name of `s` and the length of its third name, with its tag. -/
def relabel (s : Source) : Target := ⟨⟨s.inner.a, toString s.inner.c.length⟩, s.tag⟩

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.4 is not a let, a cases block on a byte or a return
  line: join point resetjp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean relabel

end CertiLeanTest.Heap.ResetHeldConstructor
