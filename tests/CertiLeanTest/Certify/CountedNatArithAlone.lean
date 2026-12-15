/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Single declarations with projections, count steps and the Nat arithmetic

`subsliceDefault s := default` is the body of the `Inhabited` instance of `String.Slice.Subslice`:

```
let _x.2 := proj[1] s; let _x.3 := proj[2] s; let _x.4 := Nat.sub _x.3 _x.2; inc _x.4;
let _x.5 := ctor_0[String.Slice.Subslice.mk] _x.4 _x.4; return _x.5
```

It projects the fields of its borrowed argument, so the contract route of one body at the LP64
header and the counted claim of the Nat arithmetic of one body do not take it, and it increments
the difference that it stores twice, so the contract route of one body at the inline-closure header
(which takes no count step) does not take it either. The contract module route takes it as the
module of its definition alone (`ContractModule.moduleAlone`): `subsliceDefault.certified.refines`
is the `EndToEnd.HeaderCountedNatArithModuleCallRefines` of `[subsliceDefault]`, from
`Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked`. It is one example:
the route takes every single declaration that projects or unboxes an object, has count steps,
passes `ContractLine.checkCounted [] []`, calls no function of `Int` and calls the Nat arithmetic
of `lean.h`. `subPair`, the same difference twice in a pair, is another.
-/

namespace CertiLean.Tactic.CountedNatArithAloneTests

open CertiLean.EndToEnd

/-- The body of the `Inhabited` instance of `String.Slice.Subslice`: the empty subslice at the end
of `s`, at the position of the length of `s` in bytes. -/
def subsliceDefault (s : String.Slice) : s.Subslice := default

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subsliceDefault

/-- The claim of `subsliceDefault` at the module of its definition alone, at the inline-closure
header. -/
example : HeaderCountedNatArithModuleCallRefines subsliceDefault.certified.program
    (List.map Closing.Input.declaration [subsliceDefault.certified.input])
    subsliceDefault.certified.function subsliceDefault.certified.declaration
    subsliceDefault.certified.code :=
  subsliceDefault.certified.refines

/-- The length of `s` in bytes, twice. -/
def subPair (s : String.Slice) : Nat × Nat :=
  let d := s.endExclusive.offset.byteIdx - s.startInclusive.offset.byteIdx
  (d, d)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subPair

/-- The claim of `subPair` at the module of its definition alone, at the inline-closure header. -/
example : HeaderCountedNatArithModuleCallRefines subPair.certified.program
    (List.map Closing.Input.declaration [subPair.certified.input])
    subPair.certified.function subPair.certified.declaration subPair.certified.code :=
  subPair.certified.refines

end CertiLean.Tactic.CountedNatArithAloneTests
