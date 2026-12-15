/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Declarations certified by `certilean`

Each `certilean f` below adds `f.certified.refines`, the theorem that the
Clight function the pipeline produces for `f` refines the impure LCNF body of
`f` over `Concrete.clightModel`, and `f.certified.returns`, the theorem that
the call of that function on the Clight values of scalar arguments returns
the Clight value of `f`'s result:

* `identity` and `second` return a parameter (the `return` fragment), on one
  and on two parameters of different rows;
* `answer` and `mask` bind a scalar literal and return it (the straight-line
  fragment), on `UInt32` and on `UInt64`.

`addOne` is not certified here; the test module `CertiLeanTest.Certify.Calls` certifies a
copy of it on the call route.
`lake exe certify CertiLean.EndToEnd.Examples` reports all five.
-/

namespace CertiLean.EndToEnd.Examples

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

/-- The constant `42` on `UInt32`. -/
def answer (_ : UInt32) : UInt32 := 42

/-- The second of two arguments of different rows. -/
def second (_ : UInt16) (y : USize) : USize := y

/-- A constant `UInt64` mask, ignoring a byte and a word. -/
def mask (_ : UInt8) (_ : UInt64) : UInt64 := 0xFF00

/-- The successor on `UInt32`, not certified in this module. -/
def addOne (x : UInt32) : UInt32 := x + 1

certilean identity
certilean answer
certilean second
certilean mask

end CertiLean.EndToEnd.Examples
