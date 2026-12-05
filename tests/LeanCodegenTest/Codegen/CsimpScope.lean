/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

/-!
# `@[csimp]` theorems in force while a function is compiled

`lake exe certify --strict` exits with 1 on this module. Each victim is defined as a function
that returns a nonzero number, and a `@[csimp]` entry in force while Lean's compiler compiles it
replaces that function by `zero`, so that its C code returns `0`. Certify compiles the module
again itself, each call of the compiler under the
`@[csimp]` entries of the environment after the last command that were in force where it began
(`compileControlled`, `csimpAtCall`), and certifies a function only when the module's code of it
is that compilation's; it lists after each function it compiled the theorems of the module among
the entries of its call, and among the trusted `@[csimp]` theorems each of them that is an
axiom, that rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or that
the kernel rejects when certify checks it again:

* `oneIsZero` is an axiom, in force by `attribute [local csimp]` inside a section only, while
  `localVictim` is compiled; it is not in force after the last command, so `localVictim` is not
  certified.
* `Scoped.twoIsZero` is an axiom, registered by `@[scoped csimp]` and in force inside the
  namespace `Scoped` only, while `Scoped.scopedVictim` is compiled; `Scoped.scopedVictim` is not
  certified either.
* `fourIsZero` is an axiom, registered by `@[csimp]` before `shadowVictim` is compiled; the true
  theorem `fourIsFour'` then replaces its entry, so the environment after the last command has
  only `fourIsFour'`, which is not trusted, and `shadowVictim` is not certified.
* `fiveIsZero` is a theorem of the false equation `five = zero`, added under
  `set_option debug.skipKernelTC true` with the proof `True.intro`, without the kernel's check;
  it uses no axiom, is in force after the last command, and the kernel rejects it when certify
  checks it again: `uncheckedVictim` is certified without `total`, `fiveIsZero` is among the
  trusted `@[csimp]` theorems and in the trust policy, and the trusted axioms are `propext`,
  `Classical.choice` and `Quot.sound`.
-/

namespace LeanCodegenTest.Codegen.CsimpScope

/-- The number `0`. -/
def zero (_ : Bool) : UInt32 := 0

/-- The number `1`. -/
def one (_ : Bool) : UInt32 := 1

/-- The false equation `one = zero`. -/
axiom oneIsZero : @one = @zero

section

attribute [local csimp] oneIsZero

/-- The number `1`; its C code returns `0`. -/
def localVictim (b : Bool) : UInt32 := one b

end

/-- The number `2`. -/
def two (_ : Bool) : UInt32 := 2

namespace Scoped

/-- The false equation `two = zero`. -/
@[scoped csimp] axiom twoIsZero : @two = @zero

/-- The number `2`; its C code returns `0`. -/
def scopedVictim (b : Bool) : UInt32 := two b

end Scoped

/-- The number `4`. -/
def four (_ : Bool) : UInt32 := 4

/-- The number `4` again. -/
def four' (_ : Bool) : UInt32 := 4

/-- The false equation `four = zero`. -/
@[csimp] axiom fourIsZero : @four = @zero

/-- The number `4`; its C code returns `0`. -/
def shadowVictim (b : Bool) : UInt32 := four b

/-- The true equation `four = four'`, whose entry replaces that of `fourIsZero`. -/
@[csimp] theorem fourIsFour' : @four = @four' := rfl

/-- The number `5`. -/
def five (_ : Bool) : UInt32 := 5

set_option debug.skipKernelTC true in
/-- The false equation `five = zero`, proved by `True.intro` without the kernel's check. -/
@[csimp] theorem fiveIsZero : @five = @zero := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

/-- The number `5`; its C code returns `0`. -/
def uncheckedVictim (b : Bool) : UInt32 := five b

end LeanCodegenTest.Codegen.CsimpScope
