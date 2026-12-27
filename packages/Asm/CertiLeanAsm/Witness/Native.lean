/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Native

/-!
# `certified_decide +native` at five goals

Each goal below is proved by `certified_decide +native` (`CertiLeanAsm.Native`): its decision
function is certified with total correctness, its C entry compiled by CompCert4Lean's verified compiler, and
the executable of the printed assembly run once on this machine. Each proof uses exactly one axiom
beyond `propext`, `Classical.choice` and `Quot.sound`: `<root>.native.observed`, the answer `true`
of that run. The goals are one example each:
- `native_int8` has a negated `Int8` literal, so its decision function has one parameter;
- `native_uint8` has three `UInt8` literals and wraps around;
- `native_nat` has no fixed-width literal, so its decision function has no parameter;
- an `example` takes the namespace `_example` for its root;
- a false goal is refuted (`refuted_by_run`): the executable answers `false`, an error, after the
  theorem `<root>.native.refuted` that this answer refutes the goal, with the standard three axioms
  only. The run is its premise, and no axiom is added (`Native.observe`, the only function that adds
  the axiom, checks the answer);
- the answer `false` is no refutation when the decision instance uses another axiom (`borrowed`):
  `Native.refute`, called by hand, rejects the theorem `refuted` with this instance and accepts it
  with Lean's. It runs nothing and calls no goal false. At a goal with the instance `borrowed` the
  tactic runs nothing, since certify gives its decision function no total correctness claim;
- `+native` with `+fast` is an error, and so is a goal with universe parameters;
- the exit of the tactic (`Decide.closeGoal`) rejects a proof with the axiom of another run;
- only the exit statuses 40 and 41 are answers. Another status, a trap, output, an executable that
  changes and a run over its time are errors (`outcome`, on short programs written by hand);
- no process is left after a run over its time, nor after a cancelled elaboration (`stopped`);
- a digest is 64 hexadecimal digits, and other output of `sha256sum` is none (`digest?`);
- the reason on another platform names that platform;
- `default_mode`, `certified_decide` without `+native` in a file that imports
  `CertiLeanAsm.Native`, adds no axiom. With `(share := 0)` its proof is from certified C code.
-/

theorem native_int8 : (-2147483649 : Int8).toInt16 = -1 := by certified_decide +native

/--
info: 'native_int8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_int8.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_int8

theorem native_uint8 : (200 : UInt8) + 100 = 44 := by certified_decide +native

/--
info: 'native_uint8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_uint8.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_uint8

theorem native_nat : (3 : Nat) + 4 = 7 := by certified_decide +native

/--
info: 'native_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_nat.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_nat

example : (5 : UInt16) * 3 = 15 := by certified_decide +native

open Lean Meta Elab Tactic in
/-- `certified_decide +native` at a false goal. Its error must be a refutation, by the one theorem
`refuted : Exits image tp 0 → ¬p` for this goal `p`, with no axiom but the standard three, and the
run must leave no axiom. -/
elab "refuted_by_run" : tactic => do
  let goal ← getMainGoal
  let tactic ← `(tactic| certified_decide +native)
  let failure ← show TermElabM _ from do
    try
      discard <| Tactic.run goal (CertiLean.Tactic.Decide.evalNativeDecide tactic)
      return none
    catch error => return some error
  let some error := failure | throwError "the goal is proved"
  unless error.toMessageData.hasTag (· == `CertiLean.refuted) do throw error
  let env ← getEnv
  let [(name, .thmInfo refuted)] :=
      env.constants.map₂.toList.filter (`native.refuted |>.isSuffixOf ·.1)
    | throwError "no theorem of the refutation"
  let .forallE _ run conclusion _ := refuted.type | throwError "no premise: {refuted.type}"
  unless run.isAppOfArity ``CertiLean.Native.Exits 3 && run.appArg! == mkNatLit 0 do
    throwError "the premise is not the run: {run}"
  unless conclusion == mkNot (← instantiateMVars (← goal.getType)) do
    throwError "another proposition: {conclusion}"
  let axioms ← CertiLean.Tactic.Axioms.of name
  unless axioms.all CertiLean.Tactic.Axioms.defaultAllowed.contains do throwError "axioms {axioms}"
  if env.contains (name.getPrefix ++ `observed) then throwError "the run leaves an axiom"
  throw error

/--
error: certified_decide +native: the proposition is false: the executable of the verified compiler's
assembly
-/
#guard_msgs (substring := true) in
example : (200 : UInt8) + 100 = 45 := by refuted_by_run

/-- A decision of `a + b = c` that uses the axiom of the run for `native_int8`. -/
@[reducible] def borrowed (a b c : UInt8) : Decidable (a + b = c) :=
  have _ := native_int8.certified_decide_1_1.native.observed
  inferInstance

-- Which axioms `Native.refute` lets through. It runs nothing, so this test calls it by hand, for
-- the goal of `native_uint8`, which is true, and for an executable that does not exist. The theorem
-- `refuted` holds all the same, since the exit of this executable with status 40 is its premise,
-- and nothing here calls the goal false. With Lean's decision of the goal the theorem has the
-- standard three axioms only. With `borrowed` the audit finds the axiom of another run and rejects
-- the theorem.
/--
info: A (audit): axioms outside [propext, Classical.choice, Quot.sound]:
[native_uint8.certified_decide_1_1.native.refuted: [native_int8.certified_decide_1_1.native.observed]]
-/
#guard_msgs (whitespace := lax) in
open Lean Meta Elab in
run_elab do
  let root := `native_uint8.certified_decide_1_1
  let borrowed ← Term.elabTermAndSynthesize (← `(borrowed 200 100 44)) none
  let decidable ← inferType borrowed
  let goal := decidable.appArg!
  let check (inst : Expr) := (CertiLean.Native.refute goal inst (root ++ `native) "of no run").run
  withoutModifyingEnv do
    if let .error why ← check (← synthInstance decidable) then
      throwError "no theorem with Lean's decision: {why.phase}: {why.reason}"
    let refuted ← getConstInfo (root ++ `native.refuted)
    let exits := mkApp3 (mkConst ``CertiLean.Native.Exits) (mkStrLit "of no run")
      (mkConst (root ++ `native.tp)) (mkNatLit 0)
    unless refuted.type == (← mkArrow exits (mkNot goal)) do
      throwError "another theorem: {refuted.type}"
    let axioms ← CertiLean.Tactic.Axioms.of refuted.name
    unless axioms.all CertiLean.Tactic.Axioms.defaultAllowed.contains do
      throwError "axioms {axioms}"
  let .error why ← withoutModifyingEnv (check borrowed)
    | throwError "a refutation by the axiom of another run"
  logInfo m!"{why.phase}: {why.reason}"

-- The goal that `refuted_by_run` refutes, with this decision.
/--
error: certified_decide +native: certify gives the decision function _example.certified_decide_1 no
total correctness claim
-/
#guard_msgs (substring := true) in
attribute [local instance high] borrowed in
example : (200 : UInt8) + 100 = 45 := by certified_decide +native

/-- error: certified_decide: `+native` goes with neither `+fast` nor `+complete` -/
#guard_msgs in
example : (7 : UInt64) + 1 = 8 := by certified_decide +native +fast

/--
error: certified_decide: the proposition is universe polymorphic:
  { down := 1 }.down = 1
-/
#guard_msgs in
theorem lifted.{u} : (ULift.up.{u} 1 : ULift Nat).down = 1 := by certified_decide +native

/-- Close the goal with the constant `proof`, as `+native` does after a run whose axiom is
`observed`. -/
elab "exit_with " proof:ident " observed " observed:ident : tactic =>
  CertiLean.Tactic.Decide.closeGoal fun _ _ => return (.const proof.getId [], [observed.getId])

example : (-2147483649 : Int8).toInt16 = -1 := by
  exit_with native_int8 observed native_int8.certified_decide_1_1.native.observed

/--
error: certified_decide: the proof depends on axioms outside
[native_uint8.certified_decide_1_1.native.observed, propext, Classical.choice, Quot.sound]:
  native_int8: [native_int8.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
example : (-2147483649 : Int8).toInt16 = -1 := by
  exit_with native_int8 observed native_uint8.certified_decide_1_1.native.observed

/-- The answer of one run of the program with these instructions, or its error. -/
def outcome (body : List String) (seconds : Nat := 60) : Lean.CoreM String := do
  let text := "\n".intercalate (["\t.text", "\t.globl _start", "_start:"] ++ body ++ [""])
  try return toString (← CertiLean.Native.run seconds text).answer
  catch error => error.toMessageData.toString

/-- The system call `exit` with this status. -/
def exitWith (status : Nat) : List String :=
  [s!"\tmovl\t${status}, %edi", "\tmovl\t$60, %eax", "\tsyscall"]

/-- The system call `write` of the byte at `symbol` to the standard error. -/
def writeByte (symbol : String) : List String :=
  ["\tmovl\t$1, %eax", "\tmovl\t$2, %edi", s!"\tleaq\t{symbol}(%rip), %rsi", "\tmovl\t$1, %edx",
    "\tsyscall"]

/-- The system call `rename`, which puts the object file in the place of the executable. -/
def replaceImage : List String :=
  ["\tmovl\t$82, %eax", "\tleaq\tobject(%rip), %rdi", "\tleaq\timage(%rip), %rsi", "\tsyscall"]

/-- The names that `replaceImage` uses, which are text, unlike the code at `_start`. -/
def names : List String :=
  ["\t.section .rodata", "object:", "\t.asciz \"program.o\"", "image:", "\t.asciz \"program\""]

#guard CertiLean.Native.statusMask == 40

#guard let digest := "".pushn 'a' 63 ++ "0"
  CertiLean.Native.digest? (digest ++ "  program") == some digest
#guard ["", "a0  program", "".pushn 'g' 64 ++ "  program", "".pushn 'a' 65].all fun output =>
  (CertiLean.Native.digest? output).isNone

-- The unsigned low word selects label 2 even when the high word is nonzero.
-- The frame operations and jump must preserve the zero flag set by cmpq.
open CertiLean.Native CompCert4Lean.X86.Asm CompCert4Lean.Lib.Integers
  CompCert4Lean.Foundation.Numbers.Rocq.Coq in
run_meta
  for reg in [ireg.RAX, .RDX, .RCX] do
    let frame := zOfInt 32
    let ret := Ptrofs.repr (zOfInt 24)
    let (allocate, _) := (instruction 0 (.Pallocframe frame ret Ptrofs.zero)).run {}
    let (free, _) := (instruction 0 (.Pfreeframe frame ret Ptrofs.zero)).run {}
    let (jump, state) := (instruction 0 (.Pjmptbl reg [posOfNat 1, posOfNat 2])).run {}
    let found ← outcome (["\tcmpq\t%rax, %rax"] ++ allocate ++ free ++
      [s!"\tmovabsq\t$4294967297, {reg64 reg}"] ++ jump ++ [".L0_2:", "\tjne\t.L0_1"] ++
      exitWith 41 ++ [".L0_1:"] ++ exitWith 40 ++ state.tables.toList)
    unless found == "true" do throwError "jump table at {reg64 reg}: {found}"

run_meta
  for (body, answer) in [(exitWith 41, "true"), (exitWith 40, "false")] do
    let found ← outcome body
    unless found == answer do throwError "{found} instead of {answer}"
  let none := "neither 40 (false) nor 41 (true)"
  for (body, reason) in [(exitWith 0, none), (exitWith 1, none), (exitWith 127, none),
      (["\tud2"], none), (writeByte "object" ++ exitWith 41 ++ names, "writes output"),
      (writeByte "_start" ++ exitWith 41, "writes something other than text"),
      (replaceImage ++ exitWith 41 ++ names, "changed while it ran")] do
    let found ← outcome body
    unless (found.splitOn reason).length > 1 do throwError "{found} instead of {reason}"
  let found ← outcome ["\tjmp\t_start"] (seconds := 1)
  unless (found.splitOn "does not finish within 1 seconds").length > 1 do throwError found

/-- Start a process that sleeps for a minute within a limit of `seconds`, and run `stop` once it
sleeps. The process must be gone when `output` ends. Returns the error of `output`, or `none` for an
interrupt. -/
def stopped (seconds : Nat) (token : IO.CancelToken) (stop : IO Unit) :
    Lean.CoreM (Option String) := IO.FS.withTempDir fun dir => do
  let ready := dir / "ready"
  let script := s!"echo $$ > {dir / "number"}; mv {dir / "number"} {ready}; exec sleep 60"
  discard <| IO.asTask (prio := .dedicated) do
    while !(← ready.pathExists) do IO.sleep 5
    stop
  let sleep : Lean.CoreM Unit := discard <| CertiLean.Native.output seconds "sh" #["-c", script]
  let ended ← (Lean.Core.CoreM.run sleep { ← read with cancelTk? := some token } (← get)).toBaseIO
  let number := (← IO.FS.readFile ready).trimAscii
  if ← System.FilePath.pathExists s!"/proc/{number}" then throwError "the process is still there"
  let .error error := ended | throwError "the process ends by itself"
  if error.isInterrupt then return none
  return some (← error.toMessageData.toString)

/--
info: certified_decide +native: `sh` does not finish within 1 seconds (option `certified.timeout`)
-/
#guard_msgs in
run_meta
  let some error ← stopped 1 (← IO.CancelToken.new) (pure ()) | throwError "an interrupt"
  Lean.logInfo error

run_meta
  let token ← IO.CancelToken.new
  if let some error ← stopped 60 token token.set then throwError error

#guard CertiLean.Native.unsupported? "" == none

#guard CertiLean.Native.unsupported? "x86_64-unknown-linux-gnu" == none

#guard CertiLean.Native.unsupported? "arm64-apple-darwin" ==
  some "its executables need x86-64 Linux, and this platform is arm64-apple-darwin"

theorem default_mode : (7 : UInt64) + 1 = 8 := by certified_decide (share := 0)

/-- info: 'default_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms default_mode
