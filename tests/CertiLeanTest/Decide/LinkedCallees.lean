/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions of another module for `CertiLeanTest.Decide.KernelLinked`

The `@[noinline]` functions that the goals of `CertiLeanTest.Decide.KernelLinked` call. That
module imports this one, so that the C file of the roots of its goals declares these functions as
external functions, and `certified_decide` links them into it (`Tactic.Decide.linkCallees`). Two
of them are compiled to auxiliary declarations, which are not constants, and a module that imports
this one calls these: `flipAfter._redArg` (`Lean.Compiler.LCNF.Decl.reduceArity`) and the
specialization `twice._at_.….flipFlip.spec_0` (`Lean.Compiler.LCNF.specialize`). A module that
imports this one and passes `flip` to `applyTo` calls the IR wrapper `flip._boxed`, which is not a
constant either.
-/

namespace CertiLean.Tactic.DecideTests.Linked

/-- Whether `code` is one of eight status codes, by a chain of comparisons of a `UInt16`, of the
shape of `Std.Http.isKnownStatusCode` (Std/Http/Data/Status.lean:42); not inlined. -/
@[noinline] def isListedCode (code : UInt16) : Bool :=
  code matches 100 | 101 | 102 | 103 | 200 | 201 | 202 | 203

/-- The negation of `Bool`, not inlined. -/
@[noinline] def flip (b : Bool) : Bool := !b

/-- `flip` applied twice, not inlined: a function of this module that calls another one. -/
@[noinline] def flipTwice (b : Bool) : Bool := flip (flip b)

/-- An enumeration of three constructors. -/
inductive Light where
  | red
  | amber
  | green

/-- Whether a light lets traffic pass, by cases on the three constructors of `Light`; not
inlined. -/
@[noinline] def Light.pass : Light → Bool
  | .red => false
  | .amber => false
  | .green => true

/-- The base-2 logarithm of a `UInt8`, not inlined: its body calls `lean_uint8_log2` of `lean.h`,
the loop of the header row `UInt8.computes_log2`. -/
@[noinline] def logTwo (x : UInt8) : UInt8 := x.log2

/-- The hash mix of `x` with itself, not inlined: its body calls `lean_uint64_mix_hash` of
`lean.h`, which has a contract in the number table and no header row. -/
@[noinline] def mixTwo (x : UInt64) : UInt64 := mixHash x x

/-- An external C function. -/
@[extern "lean_certify_test_external"]
opaque external : UInt32 → UInt32

/-- A call of `external`, not inlined: its C function has no header row and no contract. -/
@[noinline] def externalOf (x : UInt32) : UInt32 := external x

/-- Whether `n` is even, by recursion on `n` (a self call); not inlined. -/
@[noinline] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => !isEven n

/-- The negation of `b`, whatever the first argument is. The first parameter is unused, so the
compiler moves the body to the auxiliary declaration `flipAfter._redArg` of the parameter `b`
(`Lean.Compiler.LCNF.Decl.reduceArity`), which is not a constant, and a call of `flipAfter` of a
module that imports this one calls that auxiliary declaration. -/
@[noinline] def flipAfter (_ : Nat) (b : Bool) : Bool := !b

/-- `f` applied twice to `b`, specialized at each call with a known `f`. -/
@[specialize] def twice (f : Bool → Bool) (b : Bool) : Bool := f (f b)

/-- `twice flip b`, not inlined: this module specializes `twice` at `flip` into an auxiliary
declaration `twice._at_.….spec_0`, which is not a constant, and the call `twice flip b` of a
module that imports this one calls that auxiliary declaration (the specialization cache of
`Lean.Compiler.LCNF.specialize`). -/
@[noinline] def flipFlip (b : Bool) : Bool := twice flip b

/-- `f` applied to `b`, not inlined and not specialized (no `@[specialize]`): the call
`applyTo flip b` of a module that imports this one passes the closure of `flip._boxed`, the IR
wrapper of `flip` that the boxing pass of the impure phase adds (`pap flip._boxed`), which no
module stores as a mono-phase declaration. -/
@[noinline] def applyTo (f : Bool → Bool) (b : Bool) : Bool := f b

end CertiLean.Tactic.DecideTests.Linked
