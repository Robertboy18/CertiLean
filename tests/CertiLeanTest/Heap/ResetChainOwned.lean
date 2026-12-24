/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.ScalarJoinsCheck
import CertiLeanTest.Heap.ResetChainCheck

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Heap.ResetNestedCheck (contextOf pairLayouts)
open CertiLeanTest.Heap.ResetChainCheck (byteLayouts)

/-!
# `checkScalarResetWith` on a chain whose holders are read before the outermost block

Lean 4.35 compiles
`setValue g v := { g with row := { g.row with cell := { g.row.cell with value := v } } }` to the
reads `let row := g.0; inc row; let cell := row.0; inc cell; let size := g.1` before three
nested reset blocks (of `g`, `row` and `cell`), whose holders `row` and `cell` read a byte each.
The two holders are owned locals of the reset of `g` that its prefix does not read, so the layouts
of the chain come from the layouts of the owned locals (`ownedShapes`).

Each example below is one kernel evaluation (`decide +kernel`) of `checkScalarResetWith` at
`resetCalls = true` on the recorded impure body (`recording_of%`) at the read `let size := g.1`,
in the emitter context of the declaration, with no calls, no field layouts, fuel 64, the owned
locals `cell`, `row` and the owned parameters, the layouts of `Grid` at `g`, the layouts
`byteLayouts` at `row` and, when `cellShaped`, at `cell`, and the budget shown: it passes with
budget 3 and not with budget 2 or without the layouts of `cell`, so `checkScalarResetWith_sound`
gives `CoveredScalarJoinsReadyWith` for the body after the read through the constructor
`resetNestedChain`. These are one accepted example and two rejected ones;
`checkScalarResetWith_sound` holds for every program.
-/

namespace CertiLeanTest.Heap.ResetChainOwned

/-- A byte, a natural and a string. -/
structure Cell where
  /-- The byte. -/
  tag : UInt8
  /-- The natural. -/
  value : Nat
  /-- The string. -/
  key : String

/-- A cell, a byte and a natural. -/
structure Row where
  /-- The cell. -/
  cell : Cell
  /-- The byte. -/
  mark : UInt8
  /-- The natural. -/
  count : Nat

/-- A row and a natural. -/
structure Grid where
  /-- The row. -/
  row : Row
  /-- The natural. -/
  size : Nat

/-- `g` with the natural of its cell replaced by `v`: three nested reset blocks. -/
def setValue (g : Grid) (v : Nat) : Grid :=
  { g with row := { g.row with cell := { g.row.cell with value := v } } }

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- The verdict of `checkScalarResetWith` at `resetCalls = true` on the read `let size := g.1` of
`setValue` and the reset blocks after it, after the reads and increments of `row` and `cell`: in
its emitter context, with no calls, no field layouts, fuel 64, the budget `budget`, the owned
locals `cell`, `row` and the owned parameters, the layouts `pairLayouts` at `g`, `byteLayouts` at
`row` and, when `cellShaped`, at `cell`. -/
def ownedVerdict (r : Recording) (cellShaped : Bool) (budget : Nat) : Bool :=
  match r.internalized.declarations[0]? with
  | none => false
  | some d =>
      match d.value, contextOf r d, d.params.toList with
      | .code (.let row (.inc _ _ _ _ (.let cell (.inc _ _ _ _ (.let size next))))),
          some context, g :: _ =>
          let params := d.params.toList
          let owned := cell.fvarId :: row.fvarId ::
            CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId))
          let layoutsOf := fun y => if y == g.fvarId then some pairLayouts
            else if y == row.fvarId || cellShaped && y == cell.fvarId then some byteLayouts
            else none
          checkScalarResetWith context (fun _ _ => none) true budget layoutsOf (fun _ => none)
            owned [] 64 size next
      | _, _, _ => false

/-- The three nested blocks of `setValue`, at the layouts of both holders, pass with budget 3. -/
example : ownedVerdict (recording_of% setValue) true 3 = true := by decide +kernel

/-- They do not pass with budget 2. -/
example : ownedVerdict (recording_of% setValue) true 2 = false := by decide +kernel

/-- They do not pass without the layouts of the innermost holder `cell`. -/
example : ownedVerdict (recording_of% setValue) false 3 = false := by decide +kernel

end CertiLeanTest.Heap.ResetChainOwned
