/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# A small instance of the scaling benchmark

Three families of functions at small sizes, each certified by
`certify_codegen`: `arms` with 4 constructors, `nested` with 3 flags and
`tree` with 2. The large sizes stay out of the library build.
-/

namespace LeanCodegenTest.Speed.Small

/-- An enumeration with 4 constructors, represented by a byte. -/
inductive E where
  | c0
  | c1
  | c2
  | c3

/-- A distinct literal for each constructor of `E`. -/
def arms (e : E) : UInt32 :=
  match e with
  | .c0 => 1000
  | .c1 => 1001
  | .c2 => 1002
  | .c3 => 1003

certify_codegen arms

/-- The index of the first of 3 flags that holds, or `0`. -/
def nested (b1 : Bool) (b2 : Bool) (b3 : Bool) : UInt32 :=
  if b1 then 1 else if b2 then 2 else if b3 then 3 else 0

certify_codegen nested

/-- A distinct literal for each of the 4 values of 2 flags. -/
def tree (b1 : Bool) (b2 : Bool) : UInt32 :=
  if b1 then
    if b2 then
      1003
    else
      1002
  else
    if b2 then
      1001
    else
      1000

certify_codegen tree

end LeanCodegenTest.Speed.Small
