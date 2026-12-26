/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
module

/-!
# A module of the module system with a compiled function that it does not export

`CertiLeanTest.Certify.WholeModuleBuild` compares this module with changed copies of its source. No
function calls `hidden`, and `next` and `double` do not call each other.
-/

namespace CertiLeanTest.Certify.ModuleHidden

/-- A compiled function that the module does not export. -/
def hidden (n : UInt32) : UInt32 := n * n

/-- The first exported function. -/
public def next (n : UInt32) : UInt32 := n + 1

/-- The second exported function. -/
public def double (n : UInt32) : UInt32 := n + n

end CertiLeanTest.Certify.ModuleHidden
