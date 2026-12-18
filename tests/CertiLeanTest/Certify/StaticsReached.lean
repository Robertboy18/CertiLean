/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.StaticsReached
import CertiLeanTest.Certify.CasesStaticOnce
import CertiLeanTest.Certify.CountedProjection
import CertiLeanTest.Heap.RunModule

/-!
# The counted statics claims at reached memories, at a certified function

`labelOr` (`CertiLeanTest.Certify.CasesStaticOnce`) reads one ground static and one once cell,
and its `refines` is `TaggedStaticsCountedRefines` from headroom 0, at every value of the reads.
`TaggedStaticsCountedRefines.staticReached` gives the same run from every memory reached from an
initial world with statics (`TaggedStaticsCountedStaticReachedAt`), with no premise on the counts,
the relation or the validity of that memory. This is one example; the theorem is the library
theorem for every program, tables, function and body. The same holds without statics:
`keepOr` (`CountedProjection`, `ArgumentsCountedRefines` from headroom 1) and `sumSwap`
(`Heap.RunModule`, `TaggedArgumentsCountedRefines` from headroom 0) by
`ArgumentsCountedRefines.staticReached` and `TaggedArgumentsCountedRefines.staticReached`, the
library theorems for every program, function and body.
-/

namespace CertiLeanTest.Certify.StaticsReached

open CertiLean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Certify.CasesStaticOnce

/-- `refines` of `labelOr` from every memory reached from an initial world with statics, at every
value of the reads whose once cell has its type (`TaggedStaticsCountedRefines.staticReached` at
`1 + 0 < 2 ^ 31`). -/
theorem labelOr_staticReached :
    type_of% fun value typed => (labelOr.certified.refines value typed).staticReached (by decide) :=
  fun value typed => (labelOr.certified.refines value typed).staticReached (by decide)

/-- `labelOr_staticReached` is `TaggedStaticsCountedStaticReachedAt` to headroom 0 at the program
and the runtime of the inline-closure header, with one ground static and one once cell. -/
example :=
  (labelOr_staticReached :
    ∀ value, (∀ target : OnceTarget
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure),
        target ∈ _ → GeneratedValueType (value target.name) (.const target.typeName [])) →
      TaggedStaticsCountedStaticReachedAt
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure)
        (Closing.Input.headerRuntime labelOr.certified.input labelOr.certified.inline_closure)
        _ _ _ ⟨[_], value⟩ (OnceTarget.statics [_] value)
        labelOr.certified.function labelOr.certified.declaration labelOr.certified.code 0)

/-- `certilean` adds the same claim as `labelOr.certified.refines_reached`, beside `refines`
(`WarmReached.add?`, at the room of the entry headroom 0). -/
example :=
  (labelOr.certified.refines_reached :
    ∀ value, (∀ target : OnceTarget
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure),
        target ∈ _ → GeneratedValueType (value target.name) (.const target.typeName [])) →
      TaggedStaticsCountedStaticReachedAt
        (Closing.Input.headerProgram labelOr.certified.input labelOr.certified.inline_closure)
        (Closing.Input.headerRuntime labelOr.certified.input labelOr.certified.inline_closure)
        _ _ _ ⟨[_], value⟩ (OnceTarget.statics [_] value)
        labelOr.certified.function labelOr.certified.declaration labelOr.certified.code 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms labelOr_staticReached


section
open CertiLean.Tactic.CountedProjectionTests

/-- `refines` of `keepOr` from every memory reached from an initial world with statics
(`ArgumentsCountedRefines.staticReached` at `1 + 1 < 2 ^ 31`). -/
theorem keepOr_staticReached : type_of% (keepOr.certified.refines.staticReached (by decide)) :=
  keepOr.certified.refines.staticReached (by decide)

/-- `keepOr_staticReached` is `ArgumentsCountedStaticReachedAt` to headroom 0 at the program and
the runtime of the inline-closure header. -/
example :=
  (keepOr_staticReached :
    ArgumentsCountedStaticReachedAt
      (Closing.Input.headerProgram keepOr.certified.input keepOr.certified.inline_closure)
      (Closing.Input.headerRuntime keepOr.certified.input keepOr.certified.inline_closure)
      _ _ keepOr.certified.function keepOr.certified.declaration keepOr.certified.code 0)

/-- `certilean` adds the same claim as `keepOr.certified.refines_reached`, beside `refines`
(`WarmReached.add?`, at the room of the entry headroom). -/
example :=
  (keepOr.certified.refines_reached :
    ArgumentsCountedStaticReachedAt
      (Closing.Input.headerProgram keepOr.certified.input keepOr.certified.inline_closure)
      (Closing.Input.headerRuntime keepOr.certified.input keepOr.certified.inline_closure)
      _ _ keepOr.certified.function keepOr.certified.declaration keepOr.certified.code 0)

end

section
open CertiLeanTest.Heap.RunModule

/-- `refines` of `sumSwap` from every memory reached from an initial world with statics
(`TaggedArgumentsCountedRefines.staticReached` at `1 + 0 < 2 ^ 31`). -/
theorem sumSwap_staticReached : type_of% (sumSwap.certified.refines.staticReached (by decide)) :=
  sumSwap.certified.refines.staticReached (by decide)

/-- `sumSwap_staticReached` is `TaggedArgumentsCountedStaticReachedAt` to headroom 0 at the
program and the runtime of the inline-closure header. -/
example :=
  (sumSwap_staticReached :
    TaggedArgumentsCountedStaticReachedAt
      (Closing.Input.headerProgram sumSwap.certified.input sumSwap.certified.inline_closure)
      (Closing.Input.headerRuntime sumSwap.certified.input sumSwap.certified.inline_closure)
      _ _ sumSwap.certified.function sumSwap.certified.declaration sumSwap.certified.code 0)

/-- `certilean` adds the same claim as `sumSwap.certified.refines_reached`, beside `refines`
(`WarmReached.add?`, at the room of the entry headroom). -/
example :=
  (sumSwap.certified.refines_reached :
    TaggedArgumentsCountedStaticReachedAt
      (Closing.Input.headerProgram sumSwap.certified.input sumSwap.certified.inline_closure)
      (Closing.Input.headerRuntime sumSwap.certified.input sumSwap.certified.inline_closure)
      _ _ sumSwap.certified.function sumSwap.certified.declaration sumSwap.certified.code 0)

end

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms keepOr_staticReached

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sumSwap_staticReached

end CertiLeanTest.Certify.StaticsReached
