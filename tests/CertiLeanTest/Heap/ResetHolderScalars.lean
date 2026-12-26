/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Nested reset blocks whose holder reads only scalar fields

Each function below updates the inner structure `line` of its parameter, as the request builder
updates of an HTTP library do. Lean 4.35 compiles it to a reset block of `b` whose body reads the
fields of `b.line` that the update keeps and declares the reset block of `b.line`. The kept fields of
`Line` are the bytes `method` and `version`, so the holder block reads them by scalar projections
(`sproj`) only, with no object field read; `ResetPositions.write_scalar_holder` shows that such a
read leaves the reset positions of the holder as they are, so the checks of the scalar joins route
need at least one read of the holder, not an object read.

* `Builder.uri` sets the natural field `uri` of the line.
* `Builder.all` also sets both bytes, so the inner block stores them (`sset`).
* `Builder.uriH` also sets the outer natural `headers` to a literal.

All three are pinned here as certified at `CoveredScalarJoinsEntryRefines`, the claim whose world
of the boundary also relates the scalar fields of the source heap to the placed memory. The
functions are examples; the soundness theorem of the route holds for every program.
`Named.uriN`, whose reset block also binds a string constant, is outside these routes:
`certilean_before_passes` pins the message below. The counted route, one of the last passes,
certifies it.
-/

namespace CertiLeanTest.Heap.ResetHolderScalars

/-- A request line: two bytes and a natural. -/
structure Line where
  /-- The method byte. -/
  method : UInt8
  /-- The version byte. -/
  version : UInt8
  /-- The target. -/
  uri : Nat

/-- A builder: a request line and two naturals. -/
structure Builder where
  /-- The request line. -/
  line : Line
  /-- The headers. -/
  headers : Nat
  /-- The extensions. -/
  extensions : Nat

/-- `b` with `u` as the target of its line. -/
def Builder.uri (b : Builder) (u : Nat) : Builder := { b with line := { b.line with uri := u } }

/-- `b` with `m`, `v` and `u` as the method, version and target of its line. -/
def Builder.all (b : Builder) (m v : UInt8) (u : Nat) : Builder :=
  { b with line := { b.line with uri := u, method := m, version := v } }

/-- `b` with `u` as the target of its line and `3` as its headers. -/
def Builder.uriH (b : Builder) (u : Nat) : Builder :=
  { b with line := { b.line with uri := u }, headers := 3 }

/-- A builder with a name. -/
structure Named where
  /-- The request line. -/
  line : Line
  /-- The name. -/
  name : String

/-- `b` with `u` as the target of its line and `"index"` as its name. -/
def Named.uriN (b : Named) (u : Nat) : Named :=
  { b with line := { b.line with uri := u }, name := "index" }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Builder.uri

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Builder.all

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Builder.uriH

run_meta do
  for refines in [``Builder.uri.certified.refines, ``Builder.all.certified.refines,
      ``Builder.uriH.certified.refines] do
    unless ((← Lean.getConstInfo refines).type.find? (·.isConstOf
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines)).isSome do
      throwError "{refines} is not stated in CoveredScalarJoinsEntryRefines"

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.5 is not a let, a cases block on a byte or a return
  line: join point resetjp.5 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean_before_passes Named.uriN

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Named.uriN
example := (Named.uriN.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (asked := []))

end CertiLeanTest.Heap.ResetHolderScalars
