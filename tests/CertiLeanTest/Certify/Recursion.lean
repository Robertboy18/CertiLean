/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Recursive functions of each kind

Lean adds a constant `f._unsafe_rec` for every kind of recursion; only a `partial def` is an
opaque constant (the test of Lean's compiler), and certify reports a recursive function by its
kind, not by that constant:

* `count` (structural recursion), `isEven` and `isOdd` (mutual structural recursion) and
  `halve` (well-founded recursion) are definitions with equation lemmas: certify decides them
  on their bodies as any definition.
* `spin` is a `partial def`, an opaque constant: no theorem gives its value, and certify states
  no `f.certified.total` for it (total correctness); the compiler IR → C refinement and partial correctness claims are about its
  LCNF body.
* `search` and `diverge` are `partial_fixpoint` definitions, the least solutions of their
  equations (`none` on the arguments where the C code does not end): certify states no
  `f.certified.total` for them.
* `idle` (a `partial def`) and `still` (a `partial_fixpoint` definition) call themselves in an
  argument that their bodies drop, so their LCNF bodies return the argument: certify states
  their refinement (and for `idle` the results of its LCNF body), and its report gives the
  reason for no `f.certified.total`.
-/

namespace CertiLeanTest.Certify.Recursion

/-- `0` (structural recursion on the argument). -/
def count : Nat → UInt8
  | 0 => 0
  | n + 1 => count n

mutual
/-- Whether the argument is even (mutual structural recursion with `isOdd`). -/
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
/-- Whether the argument is odd (mutual structural recursion with `isEven`). -/
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

/-- `0` (well-founded recursion on the argument). -/
def halve (n : Nat) : Nat := if n = 0 then 0 else halve (n / 2)
termination_by n
decreasing_by omega

/-- `0` when the C code ends (a `partial def`, an opaque constant). -/
partial def spin (x : UInt32) : UInt32 := if x == 0 then x else spin (x - 1)

/-- `some 0` (a `partial_fixpoint` definition; its C code ends on every argument). -/
def search (x : UInt32) : Option UInt32 := if x == 0 then some x else search (x - 1)
partial_fixpoint

/-- `none` (a `partial_fixpoint` definition; its C code ends on no argument). -/
def diverge (x : UInt32) : Option UInt32 := diverge (x + 1)
partial_fixpoint

/-- The argument (a `partial def` whose self call is dropped). -/
partial def idle (x : UInt32) : UInt32 := (fun _ => x) (idle x)

/-- `some` of the argument (a `partial_fixpoint` definition whose self call is dropped). -/
def still (x : UInt32) : Option UInt32 := (fun _ => some x) (still x)
partial_fixpoint

mutual
/-- `0` when the C code ends (a `partial def` of a mutual block, an opaque constant); its body
calls `pong` and is not recursive. -/
partial def ping (x : UInt32) : UInt32 := pong x
/-- `0` when the C code ends (a `partial def` of a mutual block, an opaque constant). -/
partial def pong (x : UInt32) : UInt32 := if x == 0 then x else ping (x - 1)
end

mutual
/-- `some 0` (a `partial_fixpoint` definition of a mutual block); its body calls `tock` and is
not recursive. -/
def tick (x : UInt32) : Option UInt32 := tock x
partial_fixpoint
/-- `some 0` (a `partial_fixpoint` definition of a mutual block). -/
def tock (x : UInt32) : Option UInt32 := if x == 0 then some x else tick (x - 1)
partial_fixpoint
end

end CertiLeanTest.Certify.Recursion
