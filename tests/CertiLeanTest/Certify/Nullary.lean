/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Constructors with no runtime field

The module imports only `Init`. The Lean 4.35 compiler emits a constructor with no runtime field as
`lean_box` of its index, and the source model gives it as the boxed scalar of that index
(`Runtime.ConstructorAllocation`). `noWord` returns `none`, `unitOf` the unit, `noWords` the empty
list, `natLE` an `LE` structure whose only field is a proposition, and `dotOf` the first constructor
of `Shape`: each is a `let` of a constructor with no runtime field and the index `0`, which
`BodyReadyWith.scalarConstructor` covers, so each is certified. The result types of `unitOf`,
`tokenOf` (a structure without fields), `unitDefault` (`Inhabited Unit`) and the constant
`unitConst` have one value, and their `total` returns `lean_box(0)`, the tagged `0` of
`Source.Claim.MemRep.nat` (total correctness in every runtime interface,
`Tactic.Certify.calleeNatTotalTheorem?`), with `returnsValue`; those of `noWords`, `natLE`, `dotOf`,
the constant `dotConst` and `claimOf` (a structure whose only field is a proposition, with the two
values `⟨True⟩` and `⟨False⟩`) have several, and these have no `total`. `noWord` and `someByte`
return an `Option`, and their `total` reads it from the final memory (total correctness in `GeneratedRuntime
base` for every `base` with `GeneratedRuntime.ExcludesOn base`,
`Tactic.Certify.calleeGeneratedTotal?`). `byteIf` and `noneAndSome` return `none`, or a pair with
`none`, next to a call of `someByte`: the module route takes them, and their `total` reads the
result from the final memory, where `none` is `lean_box(0)` (total correctness in the same runtimes, from the
refinement of the module there, `Tactic.Certify.moduleGeneratedTotal?`). `blankOf` returns the third
constructor of `Shape`, whose C code is `lean_box(2)`; `stepDone` returns the third constructor of
`Step`, the shape of `Std.IterStep.done`, and `plausibleDone` the same in a subtype, the shape of
`Std.PlausibleIterStep.done`, both `lean_box(2)`; `rawDefault` returns the empty `Raw`, a structure
around the second constructor of `Tree`, the shape of `Std.DTreeMap.Raw.instInhabited`, whose C code
is `lean_box(1)`. Each is a `let` of a constructor with no runtime field at an index above `0`,
which `BodyReadyWith.scalarConstructor` covers at every index below `2 ^ 31`, so each is
certified.
-/

namespace CertiLean.Tactic.NullaryTests

/-- `none`, ignoring a `UInt32`. -/
def noWord (_ : UInt32) : Option UInt32 := none

/-- The unit, ignoring a byte. -/
def unitOf (_ : UInt8) : Unit := ()

/-- The empty list, ignoring a `UInt32`. -/
def noWords (_ : UInt32) : List UInt32 := []

/-- The order `Nat.le`, ignoring a byte; its only field is a proposition. -/
@[instance_reducible]
def natLE (_ : UInt8) : LE Nat := ⟨Nat.le⟩

/-- A structure without fields. -/
structure Token where

/-- The token, ignoring a byte. -/
def tokenOf (_ : UInt8) : Token := {}

/-- The unit, a constant without parameters, the shape of `Unit.unit`. -/
def unitConst : Unit := ()

/-- The default unit, ignoring a byte. -/
@[instance_reducible]
def unitDefault (_ : UInt8) : Inhabited Unit := ⟨()⟩

/-- A structure whose only field is a proposition: it has the two values `⟨True⟩` and `⟨False⟩`,
both `lean_box(0)` at runtime. -/
structure Claim where
  /-- The proposition. -/
  holds : Prop

/-- The claim `True`, ignoring a byte. -/
def claimOf (_ : UInt8) : Claim := ⟨True⟩

/-- A type with two constructors with no field around one with a `UInt32` field, so that it is not
an enumeration. -/
inductive Shape where
  | dot
  | line (length : UInt32)
  | blank

/-- `Shape.dot`, ignoring a byte. -/
def dotOf (_ : UInt8) : Shape := .dot

/-- `Shape.dot`, a constant without parameters: `lean_box(0)` at a type with several values, the
shape of `Lean.instInhabitedName`. -/
def dotConst : Shape := .dot

/-- `Shape.blank`, ignoring a byte. -/
def blankOf (_ : UInt8) : Shape := .blank

/-- A step of an iteration, the shape of `Std.IterStep`: `done` is its third constructor and has
no field. -/
inductive Step (α β : Type) where
  | yield (it : α) (out : β)
  | skip (it : α)
  | done

/-- `Step.done`, ignoring a byte, the shape of `Std.IterStep.done`: `lean_box(2)`. -/
def stepDone (_ : UInt8) : Step UInt32 UInt32 := .done

/-- `Step.done` with the proof that it is `done`, ignoring a byte, the shape of
`Std.PlausibleIterStep.done`: the subtype is its value, `lean_box(2)`. -/
def plausibleDone (_ : UInt8) : {step : Step UInt32 UInt32 // step = .done} := ⟨.done, rfl⟩

/-- A binary tree, the shape of `Std.DTreeMap.Internal.Impl`: `leaf` is its second constructor
and has no field. -/
inductive Tree where
  | node (left : Tree) (key : UInt32) (right : Tree)
  | leaf

/-- A structure around a tree, the shape of `Std.DTreeMap.Raw`. -/
structure Raw where
  /-- The tree. -/
  tree : Tree

/-- The empty `Raw`, ignoring a byte, the shape of `Std.DTreeMap.Raw.instInhabited`: a structure
with one field is its field, so its C code is `lean_box(1)`. -/
@[instance_reducible]
def rawDefault (_ : UInt8) : Inhabited Raw := ⟨⟨.leaf⟩⟩

/-- `some` of a byte, out of line, so that the functions below call it. -/
@[noinline]
def someByte (x : UInt8) : Option UInt8 := some x

/-- `none`, or the call of `someByte`: a body with a call, which the module route takes. -/
def byteIf (b : Bool) (x : UInt8) : Option UInt8 := if b then someByte x else none

/-- The pair of `none` and the call of `someByte`. -/
def noneAndSome (x : UInt8) : Option UInt8 × Option UInt8 := (none, someByte x)

end CertiLean.Tactic.NullaryTests
