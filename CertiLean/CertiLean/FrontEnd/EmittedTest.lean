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
* the reading `fUnit` fails against the unit `fgUnit`, though `one` has no `g` either: a definition
  of the unit that the reading and the program both lack;
* the empty reading fails against the empty unit, within `one` and within `swapProgram`: a unit
  without a definition passes at no reading;
* `fUnit` fails against itself under a table that has no identifier of `f`: an unresolved name;
* the reading of the C file of `swapTwice` passes within `swapProgram` with the helpers of its
  unit, the empty reading fails, and the helpers are the internal functions of `swapProgram` but
  the one that the unit defines;
* the recording `noLocals`, that of `swapTwice` without the local context of its internalized
  declarations, does not evaluate: its unit is empty and `coverage` fails within `swapProgram`
  (`Emitted.evaluates_of_coverage` states this for every recording and program);
* the C file of `mix` calls `lean_uint8_sub`, `lean_uint8_shift_left`, `lean_uint16_dec_eq`,
  `lean_uint32_to_uint8`, `lean_bool_to_uint8` and `lean_uint8_add`: within its Clight program the
  text of `lean.h` gives eight of its ten helpers (`Header.textual`), their elaborations agree with
  the program (`Header.agrees`) and the reading passes the check; `lean_uint8_add`, which the text
  does not define, and `lean_io_result_mk_ok` stay embedded from the program; with the body of
  `lean_uint8_add` at `lean_uint8_sub` the elaboration still gives a program but the check fails.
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

-- the unit defines `g`, which neither the reading nor `one` has
/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) fgUnit fUnit one

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) empty empty one

/-- The tables of `table false` without identifiers. -/
def noNames : Elab.Table := { table false with ident := fun _ => none }

/-- info: false -/
#guard_msgs in #eval Emitted.covers noNames fUnit fUnit one

/-- The reading of the C file of `swapTwice`. -/
def swapReading : Surface.TranslationUnit :=
  (parseChars swapUnit.render.toList).toOption.getD ⟨[]⟩

#guard Emitted.covers (table false) swapUnit swapReading swapProgram

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) swapUnit empty swapProgram

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) empty empty swapProgram

#guard (Emitted.helpers (table false) swapUnit swapProgram).length +
    (Emitted.defined (table false) swapUnit).length == (Emitted.internals swapProgram).length

#guard (Emitted.defined (table false) swapUnit).all fun i =>
  i.any fun i => (Emitted.internals swapProgram).contains i &&
    !(Emitted.helpers (table false) swapUnit swapProgram).contains i

/-- The recording of `swapTwice` whose internalized declarations have no local context. -/
def noLocals : LeanCodegen.EndToEnd.Recording :=
  { swapTwice.codegen.record with
    internalized := { swapTwice.codegen.record.internalized with locals := {} } }

#guard (LeanCodegen.EndToEnd.evaluate (LeanCodegen.EndToEnd.Config.lp64With false) noLocals) matches
  .error _

#guard (unitOf noLocals false).items.isEmpty

/-- info: false -/
#guard_msgs in #eval Emitted.coverage (table false) (unitOf noLocals false) swapProgram

/-- info: true -/
#guard_msgs in #eval Emitted.coverage (table false) swapUnit swapProgram

/-- A function whose C file calls five `lean.h` functions of the text that no other test reaches,
and `lean_uint8_add`, which the text does not define. -/
def mix (a b : UInt8) (c d : UInt16) (e : UInt32) (f : Bool) : UInt8 :=
  ((a - b) <<< e.toUInt8) + f.toUInt8 + (if c == d then 1 else 0)

record_codegen mix

/-- The unit of the C file of `mix`. -/
def mixUnit : Surface.TranslationUnit := unitOf mix.codegen.record false

/-- The Clight program of the C file of `mix`, with the CompCert helpers, the header and the
declarations of the initializers. -/
def mixProgram : Clight.program :=
  Entry.clight (fun input _ _ => Declarations.extend input
      ((Declarations.initializers mix.codegen.record).getD []))
    (Entry.target mix.codegen.record 0 false false)

/-- The reading of the C file of `mix`. -/
def mixReading : Surface.TranslationUnit :=
  (parseChars mixUnit.render.toList).toOption.getD ⟨[]⟩

#guard (Emitted.helpers (table false) mixUnit mixProgram).length == 10

#guard mixProgram.prog_defs.filterMap (fun d =>
    (Header.textual (table false) mixReading d).map (·.1.name)) ==
  ["lean_box", "lean_usize_to_nat", "lean_unsigned_to_nat", "lean_uint8_sub",
    "lean_uint8_shift_left", "lean_uint16_dec_eq", "lean_uint32_to_uint8", "lean_bool_to_uint8"]

-- helpers that stay embedded from the program
#guard ["lean_uint8_add", "lean_io_result_mk_ok"].all fun n =>
  (Emitted.helpers (table false) mixUnit mixProgram).contains (identOf n) &&
    (mixProgram.prog_defs.find? (·.1 == identOf n)).all fun d =>
      (Header.textual (table false) mixReading d).isNone

#guard Header.agrees (table false) mixReading mixProgram
#guard Emitted.coverage (table false) mixUnit mixProgram

/-- `mixProgram` with the body of `lean_uint8_add` at `lean_uint8_sub`. -/
def swapped : Clight.program :=
  let body := (mixProgram.prog_defs.find? (·.1 == identOf "lean_uint8_add")).map (·.2)
  { mixProgram with
    prog_defs := mixProgram.prog_defs.map fun d =>
      if d.1 == identOf "lean_uint8_sub" then (d.1, body.getD d.2) else d }

#guard (Elab.program (table false) mixReading swapped).isSome
#guard !Header.agrees (table false) mixReading swapped
#guard !Emitted.coverage (table false) mixUnit swapped

end CertiLean.FrontEnd.EmittedTest
