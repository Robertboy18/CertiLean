/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Lean.Compiler.LCNF.Basic
public import CertiLean.EndToEnd.Recording
public import CertiLean.Runtime.Model

/-!
# The byte parameters and the `false` arm of the recorded self tail loops

The recorded self tail loops `EndToEnd.FlipLoop.flipLoop (b : Bool) (x : UInt8)` and
`EndToEnd.ShiftLoop.shiftLoop (b : Bool) (x y : UInt8)` begin with the same two parameters: Lean
4.37 internalizes `b` as the owned `UInt8` parameter `b.1` with free variable `_uniq.1`, and `x`
as `x.2` with `_uniq.2`. They are defined once here, and both examples state their parameter
lists with them.

Both bodies are the same `cases b.1`, whose arm on `false` is `return x.2`; they differ only in the
arm on `true`. `loopCode trueArm` is that body for the arm `trueArm` on `true`, and both examples
define their bodies as instances of it. `falseExecution` runs the arm on `false` once for both, for
any arm on `true`, any primitives and any join points.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LoopParameters

open Lean
open Lean.Compiler.LCNF

/-- The parameter `b` (`b.1`, free variable `_uniq.1`, type `UInt8`) of a recorded loop. -/
abbrev bParameter : Param .impure :=
  parameter 1 (.num `b 1) uint8

/-- The parameter `x` (`x.2`, free variable `_uniq.2`, type `UInt8`) of a recorded loop. -/
abbrev xParameter : Param .impure :=
  parameter 2 (.num `x 2) uint8

/-- The body of a recorded loop: `cases b.1` with the arm `return x.2` on `false` (constructor tag
`0`) and the arm `trueArm` on `true` (tag `1`). -/
abbrev loopCode (trueArm : Code .impure) : Code .impure :=
  .cases
    (.mk ``UInt8 uint8 (uniqFVarId 1)
      ⟨[.ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 2)),
        .ctorAlt (constructor ``Bool.true 1) trueArm]⟩)

/-- The body `loopCode trueArm` of a recorded loop, for any arm `trueArm` on `true`, from a state
binding `b.1` to `false` (the byte `0`), returns the value of `x.2`, in the same state, in the
runtime model of any primitives and from any join points. -/
theorem falseExecution {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    {trueArm : Code .impure} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (bRead : state.read (uniqFVarId 1) = some (.scalar (.uint8 0)))
    (xRead : state.read (uniqFVarId 2) = some value) :
    Exec (CertiLean.Runtime.model primitives) joins state
      (loopCode trueArm) (.returned value state) :=
  .cases (tag := 0) (body := .return (uniqFVarId 2))
    (show state.read (uniqFVarId 1) = _ from bRead)
    (CertiLean.Runtime.Value.readTag?_uint8 primitives.smallTags 0 state) rfl
    (.return xRead)

end CertiLean.EndToEnd.LoopParameters
