/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Emitted
import CertiLeanAsm.FrontEnd.ElabTest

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
* the reading `fUnit` fails against the unit `ffUnit`, which defines `f` twice, and under the table
  `collide`, which maps `g` to the identifier of `f`, against the unit `fgUnit`: the identifiers of
  the two are the same both ways and those of the reading are distinct, but those of the unit are
  not; `fgUnit` fails against itself under `collide` too; `shared_fails` proves it for every
  unit two of whose definitions have one identifier, every table, reading and Clight program, and
  `twice_fails` for every unit with each definition twice (`Emitted.length_of_covers`);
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
  text of `lean.h` gives nine of its ten helpers (`Header.textual`), their elaborations agree with
  the program (`Header.agrees`) and the reading passes the check; `lean_uint8_add`, which the text
  does not define, stays embedded from the program; with the body of
  `lean_uint8_add` at `lean_uint8_sub` the elaboration still gives a program but the check fails.
-/

namespace CertiLean.FrontEnd.EmittedTest

open CertiLean.FrontEnd.ElabTest
open CertiLean.EmitC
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

/-- The reading `fUnit` with its definition of `f` twice. -/
def ffUnit : Surface.TranslationUnit := ⟨fUnit.items ++ fUnit.items⟩

-- the unit defines `f` twice and the reading once: the identifiers are the same both ways and those
-- of the reading are distinct, but those of the unit are not
#guard
  let expected := Emitted.defined (table false) ffUnit
  let ids := Emitted.defined (table false) fUnit
  expected.length == 2 && expected.all ids.contains && ids.all expected.contains &&
    decide ids.Nodup && !decide expected.Nodup

/-- info: false -/
#guard_msgs in #eval Emitted.covers (table false) ffUnit fUnit one

/-- The tables of `table false` with the identifier of `f` at `g` too. -/
def collide : Elab.Table :=
  { table false with ident := fun n => (table false).ident (if n = "g" then "f" else n) }

-- under `collide` the unit `fgUnit` defines two functions of distinct names at one identifier, the
-- reading `fUnit` only the first: the identifiers are the same both ways and those of the reading
-- are distinct, but those of the unit are not
#guard match Elab.definitions fgUnit with
  | [d, e] => d.name != e.name && (collide.ident d.name).isSome &&
      collide.ident d.name == collide.ident e.name
  | _ => false
#guard
  let expected := Emitted.defined collide fgUnit
  let ids := Emitted.defined collide fUnit
  expected.all ids.contains && ids.all expected.contains && decide ids.Nodup &&
    !decide expected.Nodup

/-- info: false -/
#guard_msgs in #eval Emitted.covers collide fgUnit fUnit one

/-- info: false -/
#guard_msgs in #eval Emitted.covers collide fgUnit fgUnit one

/-- **A unit two of whose definitions have one identifier fails against every reading (every
table, unit, reading and Clight program).** The definitions `d` before `e` of `u`, of one name or of
two names that `t` maps to one identifier, give `Emitted.defined t u` the same entry twice. -/
theorem shared_fails (t : Elab.Table) (u r : Surface.TranslationUnit) (q : Clight.program)
    {d e : Surface.FunctionDefinition} (two : [d, e].Sublist (Elab.definitions u))
    (same : t.ident d.name = t.ident e.name) : Emitted.covers t u r q = false := by
  cases covered : Emitted.covers t u r q
  · rfl
  · simp only [Emitted.covers, Emitted.defined, Bool.and_eq_true] at covered
    have distinct := (of_decide_eq_true covered.1.2).sublist
      (two.map fun d : Surface.FunctionDefinition => t.ident d.name)
    simp [same] at distinct

/-- **A unit with each of its definitions twice fails against the reading with each once (every
unit, table and Clight program).** By `Emitted.length_of_covers` the two would define as many
functions, so the unit would define none, and `covers` rejects a unit without a definition. -/
theorem twice_fails (t : Elab.Table) (u : Surface.TranslationUnit) (q : Clight.program) :
    Emitted.covers t ⟨u.items ++ u.items⟩ u q = false := by
  have twice : Elab.definitions ⟨u.items ++ u.items⟩ = Elab.definitions u ++ Elab.definitions u :=
    List.filterMap_append
  cases covered : Emitted.covers t ⟨u.items ++ u.items⟩ u q
  · rfl
  · have same := Emitted.length_of_covers covered
    rw [twice, List.length_append] at same
    have none : Elab.definitions u = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Emitted.covers, Emitted.defined, twice, none] at covered

/-- info: 'CertiLean.FrontEnd.EmittedTest.twice_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twice_fails
/-- info: 'CertiLean.FrontEnd.EmittedTest.shared_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shared_fails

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
def noLocals : CertiLean.EndToEnd.Recording :=
  { swapTwice.certified.record with
    internalized := { swapTwice.certified.record.internalized with locals := {} } }

#guard (CertiLean.EndToEnd.evaluate (CertiLean.EndToEnd.Config.lp64With false) noLocals) matches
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

certilean_record mix

/-- The unit of the C file of `mix`. -/
def mixUnit : Surface.TranslationUnit := unitOf mix.certified.record false

/-- The Clight program of the C file of `mix`, with the CompCert helpers, the header and the
declarations of the initializers. -/
def mixProgram : Clight.program :=
  Entry.clight (fun input _ _ => Declarations.extend input
      ((Declarations.initializers mix.certified.record).getD []))
    (Entry.target mix.certified.record 0 false false)

/-- The reading of the C file of `mix`. -/
def mixReading : Surface.TranslationUnit :=
  (parseChars mixUnit.render.toList).toOption.getD ⟨[]⟩

#guard (Emitted.helpers (table false) mixUnit mixProgram).length == 10

#guard mixProgram.prog_defs.filterMap (fun d =>
    (Header.textual (table false) mixReading d).map (·.1.name)) ==
  ["lean_box", "lean_io_result_mk_ok", "lean_usize_to_nat", "lean_unsigned_to_nat", "lean_uint8_sub",
    "lean_uint8_shift_left", "lean_uint16_dec_eq", "lean_uint32_to_uint8", "lean_bool_to_uint8"]

-- the helper that stays embedded from the program
#guard ["lean_uint8_add"].all fun n =>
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
