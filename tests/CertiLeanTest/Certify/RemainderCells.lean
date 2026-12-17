/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Remainders of the `Int` arithmetic at once cells

`remOnly n := n.emod 1000000007` reads its divisor, a closed term, through its once cell and calls
`Int.emod`, a remainder of the `Int` arithmetic of `lean.h`:

```
let _x.4 := _closed_0; let _x.5 := Int.emod n _x.4; return _x.5
```

It has no count step and no drop, and the contract module route takes the calls of a remainder only
with drops (a remainder returns its first argument itself on a zero divisor, so its result is not a
new object). The route takes such a body alone (`ContractModule.moduleAlone`) with count steps and
drops (`remainderCells` in `ContractModule.certify`), at the claim of both tables with the `Int`
arithmetic, `EndToEnd.CountedDropsIntArithTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`; when the closed
term is a small `Int` literal, as here, it is evaluated at the inline-closure header, at
`EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`. The theorem
holds at every value of `drops` and of count steps. `spanOf`, a copy of the body of
`Std.Time.Duration.ofNanoseconds` over a structure of two `Int`s, calls `Int.tdiv` and `Int.tmod` of
the same closed term and builds the pair: the route takes it at the same claim. These are examples:
the route takes every single declaration that reads a closed term through a once cell, has no
count step and calls a remainder and otherwise only the `Int` arithmetic of `lean.h` and
comparisons of the contract registry; one that also projects a field takes it at the inline-closure
header, at `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`.

`spanAdd` and `spanSub`, the bodies of `Std.Time.Duration.add` and `Std.Time.Duration.sub`, project
the fields of two spans, multiply and add them with the `Int` arithmetic, release the temporaries
and call `spanOf`, which is not inlined: the route takes each with `spanOf` as a module of two
definitions at the inline-closure header, at
`EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`. These are examples too: the route
takes every module of that shape.

`remToNat`, the shape of `UInt64.ofInt`, also calls `Int.toNat`, a function of `Int` outside that
arithmetic: it stays rejected, and so does `secsToNat`, which does so at a field of a structure.
-/

namespace CertiLean.Tactic.RemainderCellsTests

/-- The remainder of an `Int` by a closed divisor. -/
def remOnly (n : Int) : Int := n.emod 1000000007

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean remOnly

/-- The claim of `remOnly`: both tables with the `Int` arithmetic, with drops. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ remOnly.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines remOnly.certified.program
      [remOnly.certified.input] remOnly.certified.module_statics remOnly.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [remOnly.certified.input])
      remOnly.certified.function remOnly.certified.declaration remOnly.certified.code :=
  remOnly.certified.refines value typed

/-- Seconds and nanoseconds, as the fields of `Std.Time.Duration`. -/
structure Span where
  secs : Int
  nanos : Int

/-- The body of `Std.Time.Duration.ofNanoseconds`: the quotient and remainder of a nanosecond
count by `10 ^ 9`, truncated toward zero. Not inlined, so that `spanAdd` and `spanSub` call it as
`Std.Time.Duration.add` and `Std.Time.Duration.sub` call `Std.Time.Duration.ofNanoseconds`. -/
@[noinline] def spanOf (n : Int) : Span := ⟨n.tdiv 1000000000, n.tmod 1000000000⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanOf

/-- The claim of `spanOf`: the same route. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ spanOf.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines spanOf.certified.program
      [spanOf.certified.input] spanOf.certified.module_statics spanOf.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [spanOf.certified.input])
      spanOf.certified.function spanOf.certified.declaration spanOf.certified.code :=
  spanOf.certified.refines value typed

/-- The body of `Std.Time.Duration.add`: the nanoseconds of both spans, added, through
`spanOf`. -/
def spanAdd (a b : Span) : Span :=
  spanOf (a.secs * 1000000000 + a.nanos + (b.secs * 1000000000 + b.nanos))

/-- The body of `Std.Time.Duration.sub`: `spanAdd` at the negated second span, inlined. -/
def spanSub (a b : Span) : Span :=
  spanOf (a.secs * 1000000000 + a.nanos + ((-b.secs) * 1000000000 + -b.nanos))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanAdd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spanSub

open Lean in
-- The claims of `spanAdd` and `spanSub`, modules of two definitions that project fields, are the
-- one of both tables with drops and the `Int` arithmetic at the inline-closure header.
#guard_msgs in
run_meta do
  for f in [``spanAdd, ``spanSub] do
    let info ← getConstInfo (f ++ `certified ++ `refines)
    unless info.type.getForallBody.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines do
      throwError "unexpected claim of {f}: {info.type}"

/-- The shape of `UInt64.ofInt`: a remainder by a closed term, then `Int.toNat`. -/
def remToNat (n : Int) : Nat := (n.emod 18446744073709551616).toNat

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.RemainderCellsTests.remToNat (witness read (hole), without node checks): let _x.6 := Int.emod n.4 _uniq.5; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean remToNat

/-- A field of a structure, a remainder by a closed term, then `Int.toNat`: at the inline-closure
header, also outside the route. -/
def secsToNat (s : Span) : Nat := (s.secs.emod 60).toNat

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.RemainderCellsTests.secsToNat (witness value (read (hole)), without node checks): let _x.6 := Int.emod _uniq.4 _uniq.5; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean secsToNat

end CertiLean.Tactic.RemainderCellsTests
