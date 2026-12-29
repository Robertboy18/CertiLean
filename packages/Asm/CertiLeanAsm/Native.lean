/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Decide
import CertiLeanAsm.Entry
import CertiLeanAsm.Native.Print
import Lean.Meta.Tactic.BVDecide.External

/-!
# `certified_decide +native`: a proof from one run of the verified compiler's executable

For a closed goal `p`, `certified_decide +native`
1. builds the decision function `g` of `p` (the fixed-width literals of `p` become its parameters,
   as for the run route of `certified_decide`) and certifies it with total correctness: its C function
   computes `g` at every input (`g.certified.total`, with `g.certified.returns`);
2. compiles the C entry that calls `g` at the literals with CompCert4Lean's verified compiler,
   by `computes_witness` in the namespace `g.native`: the x86-64 assembly `g.native.tp` and the
   theorem `g.native.computes`, that the only behaviour of `tp` in CompCert4Lean's x86-64
   semantics is to terminate with the word of `g` at the literals (`word%`, `0` or `1`);
3. prints `tp` as GNU assembler text (`Native.text`), assembles and links it with `as` and
   `ld -static`, and runs the executable once (`observe`). Its exit status is 40 for the result `0`
   and 41 for `1` (`statusMask`);
4. when the run exits with status 41, adds the axiom `g.native.observed : Exits image tp 1`, the
   one statement that the run gives, with the SHA-256 `image` of the executable in it and the
   SHA-256 of the assembly text in its docstring (`observe`, the only function that adds it,
   checks the answer itself);
5. proves `p` by `of_exits` from `computes` and `observed`.

`of_exits` holds for every program and proposition. The axiom is the only trusted step of a proof:
it holds when the printer, the assembler, the linker, the loader and the processor run `tp` as
CompCert4Lean's semantics does. A run that exits with status 40 is an error, which says that `p` is
false only once the kernel has checked the theorem `g.native.refuted : Exits image tp 0 → ¬p` for
this `p` and the instance that decides it, and its audit finds no axiom but the standard three
(`refute`, by `not_of_exits`). Only `Decide.nativeProof`, which has seen that run, gives this error.
The run is the premise of that theorem, under the same trust, and becomes no axiom. Any other status
is an error too, `0` and `1` included: a trap, a signal or a failed start is no answer. A run that
writes output, which a printed program never does, that changes its executable, or that takes longer
than the option `certified.timeout` is an error as well. No axiom is added then.
-/

/-- Also require Rattle's x86 model to observe the executable's exit status. -/
register_option certified.rattle : Bool := {
  defValue := false
  descr := "Cross-check the static ELF with Rattle's x86-run during certified_decide +native."
}

namespace CertiLean.Native

open Lean Meta Elab Term Command
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- The x86-64 program `tp` terminates in CompCert4Lean's semantics with a result whose low byte is
`status`: what the exit status `status` of a run of an executable of `tp` reports. `image` names
the executable that ran (the SHA-256 of its bytes); it does not enter the meaning. -/
def Exits (_image : String) (tp : CompCert4Lean.X86.Asm.program) (status : Nat) : Prop :=
  ∃ xi t r, program_behaves (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi tp)
      (Terminates t r) ∧
    intOfZ (CompCert4Lean.Lib.Integers.Int.unsigned r) % 256 = status

section

variable {p : Prop} [Decidable p] {image : String} {tp : CompCert4Lean.X86.Asm.program}
    (computes : ∀ xi b,
      program_behaves (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi tp) b ↔
        b = Terminates CompCert4Lean.Common.Events.E0
          (CertiLean.Translate.int32 (decide p).toUInt8.toUInt32))

include computes

/-- **The exit status of a program that computes `decide p` is the value of `decide p`** (every
program, every proposition): the only behaviour of `tp` is to terminate with the word of `decide p`,
so an exit with status `1` means `true` and one with status `0` means `false`. -/
theorem decide_of_exits (answer : Bool) (exits : Exits image tp answer.toNat) :
    decide p = answer := by
  obtain ⟨xi, t, r, behaves, status⟩ := exits
  have h := (computes xi _).1 behaves
  injection h with _ hr
  subst hr
  revert status
  cases decide p <;> cases answer <;> decide

/-- **A program that computes `decide p` and exits with status `1` proves `p`**
(`decide_of_exits`). -/
theorem of_exits (exits : Exits image tp 1) : p :=
  of_decide_eq_true (decide_of_exits computes true exits)

/-- **A program that computes `decide p` and exits with status `0` refutes `p`**
(`decide_of_exits`). -/
theorem not_of_exits (exits : Exits image tp 0) : ¬p :=
  of_decide_eq_false (decide_of_exits computes false exits)

end

/-- What one run of the executable of an assembly text gives: the SHA-256 of the text and of the
executable, and the answer. -/
structure Run where
  /-- The SHA-256 of the assembly text. -/
  text : String
  /-- The SHA-256 of the executable, the same before and after the run. -/
  image : String
  /-- The answer: `false` for the exit status `statusMask` and `true` for `statusMask + 1`. -/
  answer : Bool

/-- The output and the exit status of `cmd args`, run in the directory `cwd` without input. After
`seconds` seconds, and when the elaboration is cancelled, the process and those that it started are
killed, and the call is an error. -/
def output (seconds : Nat) (cmd : String) (args : Array String := #[])
    (cwd : Option System.FilePath := none) : CoreM IO.Process.Output := do
  let ended ← try
      Meta.Tactic.BVDecide.External.runInterruptible seconds { cmd, args, cwd, setsid := true }
    catch _ => throwError "certified_decide +native: `{cmd}` does not start (is it in `PATH`?), or \
      it writes something other than text"
  let .success output := ended
    | throwError "certified_decide +native: `{cmd}` does not finish within {seconds} seconds \
        (option `certified.timeout`)"
  return output

/-- The digest in the output of `sha256sum`: 64 hexadecimal digits before the first space. -/
def digest? (output : String) : Option String :=
  let digits := (output.splitOn " ").headD ""
  if digits.length == 64 && digits.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') then some digits
  else none

/-- Assembles the text `asm` with `as`, links it with `ld -static` and runs the executable once, in
a new temporary directory, each program for at most `seconds` seconds. A run that writes output,
that ends with another status than `statusMask` and `statusMask + 1`, or after which the executable
is another one, is an error: `Native.text` prints no such program, so something else has run. -/
def run (seconds : Nat) (asm : String) : CoreM Run := IO.FS.withTempDir fun dir => do
  let source := dir / "program.s"
  let object := dir / "program.o"
  let image := dir / "program"
  IO.FS.writeFile source asm
  let tool (cmd : String) (args : Array String) : CoreM String := do
    let out ← output seconds cmd args
    unless out.exitCode == 0 do
      throwError "certified_decide +native: `{cmd}` fails with status {out.exitCode}: {out.stderr}"
    return out.stdout
  let sha256 (path : System.FilePath) : CoreM String := do
    let some digest := digest? (← tool "sha256sum" #[path.toString])
      | throwError "certified_decide +native: `sha256sum` gives no SHA-256 for {path}"
    return digest
  discard <| tool "as" #["--64", "-o", object.toString, source.toString]
  discard <| tool "ld" #["-static", "-o", image.toString, object.toString]
  let text ← sha256 source
  let hash ← sha256 image
  let out ← output seconds image.toString (cwd := dir)
  unless out.stdout.isEmpty && out.stderr.isEmpty do
    throwError "certified_decide +native: the executable writes output, which its program does not \
      (SHA-256 {hash})"
  unless (← sha256 image) == hash do
    throwError "certified_decide +native: the executable changed while it ran (SHA-256 {hash})"
  let answer := out.exitCode ^^^ statusMask
  unless answer ≤ 1 do
    throwError "certified_decide +native: the executable ends with status {out.exitCode}, neither \
      {statusMask} (false) nor {statusMask + 1} (true) (SHA-256 {hash})"
  -- Both observations refer to the same ELF. A model run is an extra
  -- rejection check and never supplies a proof or replaces the native run.
  if certified.rattle.get (← getOptions) then
    let model ← output seconds "x86-run" #[image.toString] (cwd := dir)
    unless model.exitCode == out.exitCode && model.stdout.isEmpty && model.stderr.isEmpty do
      throwError "certified_decide +native: Rattle disagrees or produced output \
        (native {out.exitCode}, x86-run {model.exitCode}, SHA-256 {hash})"
    unless (← sha256 image) == hash do
      throwError "certified_decide +native: the executable changed during x86-run (SHA-256 {hash})"
  return { text, image := hash, answer := answer == 1 }

/-- Why the executables of this module cannot run on the platform `target`, if they cannot: they are
static x86-64 executables that end with a system call of Linux. A Lean that does not know its
platform (`""`) tries. -/
def unsupported? (target := System.Platform.target) : Option String :=
  if target.isEmpty || target.startsWith "x86_64" && (target.splitOn "linux").length > 1 then none
  else some s!"its executables need x86-64 Linux, and this platform is {target}"

private unsafe def programUnsafe (name : Name) : CoreM CompCert4Lean.X86.Asm.program :=
  evalConst CompCert4Lean.X86.Asm.program name

/-- The value of the assembly program `name`, from its compiled code. -/
@[implemented_by programUnsafe]
opaque program (name : Name) : CoreM CompCert4Lean.X86.Asm.program

set_option hygiene false in
/-- `computes_witness` in the namespace `g.native` at the call of `g` at `lits`: the commands
`namespace g`, `computes_witness native (call := g (given% 0) … (given% k-1)) …`, `end g`, with
`lits` frozen for the namespace `g` (`freeze`), so that the call is `g` at exactly the literals
of the goal. -/
def witness (g : Name) (lits : Array Expr) : CoreM Unit := do
  CertiLean.freeze g lits
  withOptions (Elab.async.set · false) <| liftCommandElabM do
    let ns := mkIdent g
    let args ← (Array.range lits.size).mapM fun i => `(given% $(Syntax.mkNumLit (toString i)))
    let call := Syntax.mkApp (mkCIdent g) args
    elabCommand (← `(namespace $ns))
    elabCommand (← `(computes_witness $(mkIdent `native) (call := $call)
      (entry := CertiLean.EmitC.LP64ClightContext.sourceIdentifier "certilean_entry")
      (temp := CertiLean.EmitC.LP64ClightContext.freshIdentifier 0)))
    elabCommand (← `(end $ns))

/-- Runs the executable of the text that `Native.text` prints for the assembly program `tp`, the
entry that calls `g` at `lits`, once (`run`). When it answers `true`, adds the axiom
`name : Exits image tp 1`, with the SHA-256 `image` of the executable, and the hashes and the call
in its docstring. This is the only function that adds the axiom of a run, so no axiom is added
without a run with the answer `true`. -/
def observe (seconds : Nat) (name tp g : Name) (lits : Array Expr) : MetaM Run := do
  let r ← run seconds (text (← program tp))
  unless r.answer do return r
  let type := mkApp3 (mkConst ``Exits) (mkStrLit r.image) (mkConst tp) (mkNatLit 1)
  addDecl (.axiomDecl { name, levelParams := [], type, isUnsafe := false })
  let call ← ppExpr (mkAppN (mkConst g) lits)
  addDocStringCore name s!"**Observed** (one run, trusted): the x86-64 executable with SHA-256 \
    `{r.image}`, assembled by `as` and linked by `ld -static` from the text with SHA-256 \
    `{r.text}` that `Native.text` prints for `{tp}`, the entry that calls `{call}`, exited with \
    status {statusMask + 1}, the answer `true`."
  return r

open Tactic.Certify in
/-- Checks the theorem `ns.refuted : Exits image tp 0 → ¬p` for the proposition `p` with the
decision `inst`: by the kernel, and by the audit, which must find no axiom but the standard three in
it. When one of them fails, the rejection gives the reason. This function runs nothing, and it says
nothing about the truth of `p`: the exit of the executable with the SHA-256 `image` is the premise
of the theorem. Only `Decide.nativeProof`, which has seen that exit, calls `p` false. -/
def refute (p inst : Expr) (ns : Name) (image : String) : DecisionM Unit := do
  let tp : Expr := mkConst (ns ++ `tp)
  let hash := mkStrLit image
  let type ← mkArrow (mkApp3 (mkConst ``Exits) hash tp (mkNatLit 0)) (mkNot p)
  let proof := mkAppN (mkConst ``not_of_exits) #[p, inst, hash, tp, mkConst (ns ++ `computes)]
  inPhase "K (kernel)" <| discard <| addTheorem (ns ++ `refuted) type proof
    s!"The proposition is false if the executable of `{ns ++ `tp}` exits with status {statusMask}."
  discard <| auditedAxioms [ns ++ `refuted]

end CertiLean.Native

namespace CertiLean.Tactic.Decide

open Lean Meta Elab Term Tactic
open CertiLean.Tactic.Certify

/-- A proof of `p` from one run of the executable of the verified compiler's assembly of the C
function of its decision function (`CertiLeanAsm.Native`), with the name of the axiom of that run,
or an error that says why there is none. `links` bounds the imported functions linked into the C
file. -/
def nativeProof (cfg : Config) (p inst : Expr) : TermElabM (Expr × Name) := do
  requireMonomorphic p
  let lits := literalsOf p
  let some value ← decisionFunction? p inst lits
    | throwError "certified_decide +native: the proposition with its literals as parameters is \
        not type correct"
  let g ← addRoot value
  let (linked, _) ← linkCallees g cfg.links
  try
    let certified ← match ← (certifyDeclaration g).run with
      | .ok certified => pure certified
      | .error rejection =>
        throwError "certified_decide +native: certify rejects the decision function {g}: \
          {rejection.phase}: {brief cfg.verbose rejection.reason}"
    if certified.total?.isNone then
      throwError "certified_decide +native: certify gives the decision function {g} no total \
        correctness claim: {brief cfg.verbose (certified.totalReason?.getD "no reason given")}"
    let start ← IO.getNumHeartbeats
    let errorCount : CoreM Nat :=
      return ((← Core.getMessageLog).toList.filter (·.severity == .error)).length
    let errors ← errorCount
    Native.witness g lits
    let ns := g ++ `native
    if (← errorCount) > errors || !(← getEnv).contains (ns ++ `computes) then
      throwError "certified_decide +native: computes_witness fails at the decision function {g} \
        (its errors are above)"
    withoutHeartbeatsSince start do
    let observed := ns ++ `observed
    let r ← Native.observe cfg.timeout observed (ns ++ `tp) g lits
    unless r.answer do
      -- The executable was seen to exit with `statusMask`. No other code calls `p` false.
      let run := m!"the executable of the verified compiler's assembly {ns ++ `tp} of its decision \
        function {g} exits with status {Native.statusMask} (SHA-256 {r.image})"
      match ← (Native.refute p inst ns r.image).run with
      | .ok _ => throwError (.tagged `CertiLean.refuted
          m!"certified_decide +native: the proposition is false: {run}")
      | .error why => throwError "certified_decide +native: {run}, the answer `false`, but this is \
          no refutation: {why.phase}: {why.reason}"
    return (mkAppN (mkConst ``Native.of_exits)
      #[p, inst, mkStrLit r.image, mkConst (ns ++ `tp), mkConst (ns ++ `computes),
        mkConst observed], observed)
  finally
    unlinkCallees linked

/-- `certified_decide +native`: prove the goal from one run of the executable of CompCert4Lean's
x86-64 assembly of the certified C function of its decision function (`nativeProof`). The proof
depends on the axiom `<root>.native.observed` of that run, its one trusted statement, and beyond it
on at most `propext`, `Classical.choice` and `Quot.sound` (`closeGoal`). Without `+native`, the
elaborator of `CertiLean.Tactic.Decide` runs. With it, an error of this elaborator is reported as
is (`no_fallback`). -/
@[tactic certifiedDecide, no_fallback] def evalNativeDecide : Tactic := fun stx => do
  let cfg ← elabConfig stx[1]
  unless cfg.native do throwUnsupportedSyntax
  if cfg.fast || cfg.complete then
    throwError "certified_decide: `+native` goes with neither `+fast` nor `+complete`"
  if let some why := Native.unsupported? then throwError "certified_decide +native: {why}"
  closeGoal fun p inst => do
    let (proof, observed) ← nativeProof cfg p inst
    return (proof, [observed])

end CertiLean.Tactic.Decide

#assert_axioms prefix CertiLean.Native
