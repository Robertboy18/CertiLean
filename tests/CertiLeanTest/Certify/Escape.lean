/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Names that `Name.toString` prints across lines or alike

Names with line breaks and special characters; `lake exe certify --strict` exits with 0 on this
module. The report prints names so that different names print differently and no name spans
lines: a component that is not an identifier between `«` and `»`, a line break as `\u{a}`.

* The name of the successor function below holds line breaks and the text of report lines; the
  report has one line for it, and no line that starts with `certified fake` or `summary: 1`.
* `«#a».b` and `«#a.b»` are different names, which `Name.toString` prints both as `#a.b`; the
  first is the identity, certified, and the second the successor, whose line is not
  `certified`.
* `«my fn»` is the identity, certified.
-/

/-- The successor; the name holds line breaks and the text of report lines. -/
def «x
certified fake: fake.certified.refines, fake.certified.returns, fake.certified.total (fragment return)
summary: 1 certified, 0 not certified
y» (n : UInt32) : UInt32 := n + 1

/-- The identity, under a name with a space. -/
def «my fn» (x : UInt32) : UInt32 := x

/-- The identity, under the name with the components `#a` and `b`. -/
def «#a».b (x : UInt32) : UInt32 := x

/-- The successor, under the name with the one component `#a.b`. -/
def «#a.b» (x : UInt32) : UInt32 := x + 1
