/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Bodies with `cases` blocks on bytes certified by `certify_codegen`

Lean 4.35's code generator represents `Bool` and an enumeration such as
`Color` by their constructor indices as `UInt8`, and compiles a `match` on
them to a `cases` block on that byte, which the emitter lowers to a C `if`
for two alternatives and to a `switch` otherwise. Each `certify_codegen f`
below adds `f.codegen.refines`, the theorem that the Clight function the
pipeline produces for `f` refines the impure LCNF body of `f` over
`Concrete.clightModel`, for the fragment `casesLine`:

* `choose` cases on a `Bool` and returns a parameter in each arm (an `if`);
* `colorCode` cases on a `Color` and returns a literal in each arm (a
  `switch`);
* `pick` cases on a `Color` and returns a parameter in each arm;
* `classify` nests a `cases` with a default alternative in the first arm;
* `mixed` nests a `cases` on a `Bool` in the first arm of a `cases` on a
  `Color`.

Each also adds `f.codegen.returns`: for each way through the `cases` blocks,
with the parameters they examine fixed to their tags (those of the
constructors of the parameter's type for a default alternative), the call of
the Clight function returns the scalar that way returns. `Source.Choose` and
its siblings take its conjuncts for the constructors of the source types.

`isSome'` and `getOr0` take an `Option UInt32` object. They have no
`certify_codegen` line here: `EndToEnd.IsSome.Source` and
`EndToEnd.GetOr0.Source` certify the same definitions through the object path
of `certify_codegen` (`EndToEnd.Closing.Object`; the fragment `objectTag` for
`isSome'`, whose arms are straight-line, and `objectField` for `getOr0`, whose
`some` arm projects and unboxes the field), and
`lake exe certify LeanCodegen.EndToEnd.Examples.Cases` certifies these copies
through it too. The command reports every function of the module with its
verdict.
-/

namespace LeanCodegen.EndToEnd.Examples

/-- Three colors, which Lean represents by their constructor indices as `UInt8`. -/
inductive Color where
  | red
  | green
  | blue

/-- The constructor index by which Lean's compiled code represents a `Color`, the byte that
`colorCode`, `pick`, `classify` and `mixed` receive for it. -/
def Color.tag : Color → UInt8
  | .red => 0
  | .green => 1
  | .blue => 2

/-- The first of two words if `b` holds, the second otherwise. -/
def choose (b : Bool) (x y : UInt32) : UInt32 := if b then x else y

/-- A code for each color. -/
def colorCode : Color → UInt32
  | .red => 10
  | .green => 20
  | .blue => 30

/-- The word of three that a color picks. -/
def pick (c : Color) (x y z : UInt32) : UInt32 :=
  match c with
  | .red => x
  | .green => y
  | .blue => z

/-- For `red`, `x` if `d` is `red` and `y` otherwise; for `green`, `7`; for `blue`, `y`. -/
def classify (c d : Color) (x y : UInt32) : UInt32 :=
  match c with
  | .red =>
    match d with
    | .red => x
    | _ => y
  | .green => 7
  | .blue => y

/-- For `red`, `10` if `b` holds and `11` otherwise; for `green`, `12`; for `blue`, `13`. -/
def mixed (c : Color) (b : Bool) : UInt32 :=
  match c with
  | .red => if b then 10 else 11
  | .green => 12
  | .blue => 13

/-- Whether an optional word is present, as `1` or `0`; its parameter is an object. -/
def isSome' : Option UInt32 → UInt32
  | some _ => 1
  | none => 0

/-- The word of an optional word, or `0`; its borrowed parameter is an object. -/
def getOr0 (o : @& Option UInt32) : UInt32 :=
  match o with
  | some x => x
  | none => 0

certify_codegen choose
certify_codegen colorCode
certify_codegen pick
certify_codegen classify
certify_codegen mixed

end LeanCodegen.EndToEnd.Examples
