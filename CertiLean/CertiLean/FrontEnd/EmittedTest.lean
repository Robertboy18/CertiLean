/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.FrontEnd.Emitted
import CertiLean.FrontEnd.ElabTest

/-!
# Tests of the coverage check

`Emitted.covers` on readings within a Clight program of one function and within the Clight
program of `swapTwice` (`FrontEnd.ElabTest`), by compiled code (`#guard`, and `#eval` under
`#guard_msgs` for the readings that fail; one example each):
* the program `one` has the internal function `f`, which `fUnit`, the reading of
  `uint32_t f(uint32_t x){ return 1 + 2 * 3; }`, defines: with the helpers of `fUnit`, the reading
  `fUnit` passes, and the empty reading fails though the elaboration accepts it (it embeds the
  Clight of `f` from `one`): it drops a function that the unit defines;
* the reading `fgUnit`, `fUnit` and a definition of `g`, which `one` does not have, elaborates
  (to the program of `fUnit`: `g` is not added) and fails the check: a definition only in the text;
* the reading of the C file of `swapTwice` passes within `swapProgram` with the helpers of its
  unit, the empty reading fails, and the helpers are the internal functions of `swapProgram` but
  the one that the unit defines.
-/

namespace CertiLean.FrontEnd.EmittedTest

open CertiLean.FrontEnd.ElabTest
open LeanCodegen.EmitC
open CompCert4Lean CompCert4Lean.Cfrontend

/-- The Clight program whose one definition is the internal function `int f(void) { return 0; }`
at the identifier of `f`. -/
def one : Clight.program :=
  ⟨[(identOf "f", .Gfun (.Internal (clightFunction (ret zero))))], [], identOf "f", [], _, rfl⟩

/-- The reading of `uint32_t f(uint32_t x){ return 1 + 2 * 3; }`. -/
def fUnit : Surface.TranslationUnit := (parseChars sumText.toList).toOption.getD ⟨[]⟩

/-- The reading of `uint32_t g(uint32_t x){ return x; }`. -/
def gUnit : Surface.TranslationUnit :=
  (parseChars "uint32_t g(uint32_t x){\nreturn x;\n}\n".toList).toOption.getD ⟨[]⟩

/-- The reading `fUnit` with the definition of `g` after it. -/
def fgUnit : Surface.TranslationUnit := ⟨fUnit.items ++ gUnit.items⟩

/-- The empty reading. -/
def empty : Surface.TranslationUnit := ⟨[]⟩

#guard (Elab.definitions fUnit).length == 1 && (Elab.definitions gUnit).length == 1

#guard Emitted.covers (table false) fUnit fUnit one

-- the elaboration accepts the empty reading: it embeds `f` from `one`
#guard (Elab.program (table false) empty one).isSome

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) fUnit empty one

-- the elaboration of `fgUnit` is that of `fUnit`: the definition of `g` is not added
#guard same (Elab.program (table false) fgUnit one) (Elab.program (table false) fUnit one)

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) fUnit fgUnit one

/-- The reading of the C file of `swapTwice`. -/
def swapReading : Surface.TranslationUnit :=
  (parseChars swapUnit.render.toList).toOption.getD ⟨[]⟩

#guard Emitted.covers (table false) swapUnit swapReading swapProgram

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) swapUnit empty swapProgram

#guard (Emitted.helpers (table false) swapUnit swapProgram).length +
    (Emitted.defined (table false) swapUnit).length == (Emitted.internals swapProgram).length

#guard (Emitted.defined (table false) swapUnit).all fun i =>
  i.any fun i => (Emitted.internals swapProgram).contains i &&
    !(Emitted.helpers (table false) swapUnit swapProgram).contains i

end CertiLean.FrontEnd.EmittedTest
