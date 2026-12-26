/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
module

/-!
# Functions whose type parameters are erased

Each exported function is inlined and calls a local function of this module, as `BaseAsync.bind`
calls `bindAsyncTask` in `Std.Async.Basic`. Another file of the module system does not see that the
local function ignores its type parameters, so its calls pass `lean_box(0)` for them.
-/

namespace CertiLeanTest.Certify.ErasedMember

/-- A pair with one value twice. -/
@[inline] public def twice (α : Type) (x : α) : α × α := go α x
where
  /-- Has an erased parameter. -/
  @[noinline] go (α : Type) (x : α) : α × α := (x, x)

/-- The same as an action. -/
@[inline] public def twiceIO (α : Type) (x : α) : BaseIO (α × α) := go α x
where
  /-- Has an erased parameter, and the C function has none for the world token. -/
  @[noinline] go (α : Type) (x : α) : BaseIO (α × α) := return (x, x)

/-- Runs an action and then a function on its result. -/
@[inline] public def runWith {α β : Type} (skip : Bool) (action : BaseIO α) (f : α → BaseIO β) :
    BaseIO (Option β) := go α β skip action f
where
  /-- Has two erased parameters, a scalar one and closures. -/
  @[noinline] go (α β : Type) (skip : Bool) (action : BaseIO α) (f : α → BaseIO β) :
      BaseIO (Option β) := do
    if skip then return none
    return some (← f (← action))

end CertiLeanTest.Certify.ErasedMember
