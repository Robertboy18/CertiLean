/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Scalar field reads under a `cases` on a byte parameter, through the shaped route

The module imports only `Init`. `Head.version` has the shape of
`Std.Http.Protocol.H1.Message.Head.version`: a function of a direction `dir` and a head whose type
depends on `dir`, which the Lean 4.35 compiler emits as a `cases` on the parameter `dir` (a byte,
which the C code tests with an `if`) whose two arms read the enumeration field `version` of the
head at its offset in each structure (`sproj[2, 1]` and `sproj[2, 0]`). `wordWhen` is a `cases`
on a `Bool` parameter whose arms are a `UInt32` field read and a literal.

The shaped route takes such a body as a candidate with field reads (`Shaped.candidate?` with
`Candidate.byteParameters`): the witness is `scalarCases` at the `cases` on the parameter
(`Shaped.scalarWitness`), whose arms are `projection` nodes, and the body is certified at claim
level 1 (`ScalarShapedCallRefines`, with the premises `ParametersShaped`, `ParametersClaimed`,
`HeapBelowNext` and `ScalarHeapReady` at the entry, at the shape context that claims nothing) by
`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped`, one kernel evaluation of
`BodyModule.validateScalarShaped`. The functions are examples: the validator and its closing
theorem hold for every body of this shape.

`synthPos` (the shape of the synthetic arm of `Lean.SourceInfo.getPos?`) reads the `Bool` field of
an object after an object `cases` and returns a constructor of a projected field after its
nonpersistent increment: the scalar validator has no increment, and the counted validators have no
scalar field read, so it stays rejected.
-/

namespace CertiLeanTest.Certify.ScalarReadsByte

open CertiLean.CompCert.V318.Concrete.Runtime

/-- An HTTP version. -/
inductive Version where
  | v10
  | v11
  | v20

/-- Whether a head is received or sent. -/
inductive Direction where
  | receiving
  | sending

/-- The head of a request. -/
structure RequestHead where
  method : Nat
  uri : String
  version : Version

/-- The head of a response. -/
structure ResponseHead where
  status : Nat
  reason : String
  close : Bool
  version : Version

/-- The head of a message in a direction. -/
abbrev Head : Direction → Type
  | .receiving => RequestHead
  | .sending => ResponseHead

/-- The version of a head: a `cases` on the byte `dir` whose arms read a scalar field. -/
def Head.version {dir : Direction} (m : Head dir) : Version :=
  match dir, m with
  | .receiving, m => RequestHead.version m
  | .sending, m => ResponseHead.version m

/-- A record with a word. -/
structure Words where
  name : String
  word : UInt32

/-- The word when `on`, else `0`: a `cases` on a `Bool` parameter whose first arm reads a scalar
field. -/
def wordWhen (on : Bool) (w : Words) : UInt32 :=
  if on then w.word else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Head.version
example := (Head.version.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wordWhen
example := (wordWhen.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

/-- A position that is original or synthetic, with a flag (the shape of `Lean.SourceInfo`). -/
inductive Info where
  | original (leading : String) (pos : Nat) (trailing : String) (endPos : Nat)
  | synthetic (pos : Nat) (endPos : Nat) (canonical := false)
  | none

/-- The position of a canonical synthetic `Info`. Its body is a `cases` on the object `info` whose
arm reads the scalar field `canonical` before its own `cases`: the discriminant is an object, not a
parameter of scalar type, so this body is outside the route above and stays rejected. -/
def synthPos (info : Info) : Option Nat :=
  match info with
  | .synthetic (pos := pos) (canonical := true) .. => some pos
  | _ => none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReadsByte.synthPos (witness cases [hole, value (leaf)], without node checks): let canonical.2 := sproj[2, 0] info.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean synthPos

end CertiLeanTest.Certify.ScalarReadsByte
