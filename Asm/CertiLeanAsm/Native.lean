/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Decide
import CertiLeanAsm.Entry
import CertiLeanAsm.Native.Print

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
   `ld -static`, and runs the executable once (`observe`);
4. when the run exits with status `1`, adds the axiom `g.native.observed : Exits image tp 1`, the
   one statement that the run gives, with the SHA-256 `image` of the executable in it and the
   SHA-256 of the assembly text in its docstring (`observe`, the only function that adds it,
   checks the status itself);
5. proves `p` by `of_exits` from `computes` and `observed`.

`of_exits` holds for every program and proposition. The axiom is the only trusted step of a proof:
it holds when the printer, the assembler, the linker, the loader and the processor run `tp` as
CompCert4Lean's semantics does. A run that exits with status `0` refutes `p` under the same trust
and is an error; any other status (a trap, a signal) is an error too. No axiom is added then.
-/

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

/-- **A program that computes `decide p` and exits with status `1` proves `p`** (every program,
every proposition): when the only behaviour of `tp` is to terminate with the word of `decide p`,
an exit with status `1` means that `decide p` is `true`. -/
theorem of_exits {p : Prop} [Decidable p] {image : String} {tp : CompCert4Lean.X86.Asm.program}
    (computes : ∀ xi b,
      program_behaves (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi tp) b ↔
        b = Terminates CompCert4Lean.Common.Events.E0
          (CertiLean.Translate.int32 (decide p).toUInt8.toUInt32))
    (exits : Exits image tp 1) : p := by
  obtain ⟨xi, t, r, behaves, status⟩ := exits
  have h := (computes xi _).1 behaves
  injection h with _ hr
  subst hr
  revert status
  cases hp : decide p
  · intro h
    exact absurd h (by decide)
  · intro _
    exact of_decide_eq_true hp

/-- What one run of the executable of an assembly text gives: the SHA-256 of the text and of the
executable, and the exit status. -/
structure Run where
  /-- The SHA-256 of the assembly text. -/
  text : String
  /-- The SHA-256 of the executable. -/
  image : String
  /-- The exit status of the run, `128 + n` for a run ended by the signal `n`. -/
  status : UInt32

/-- The SHA-256 of a file, by `sha256sum`. -/
def sha256 (path : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[path.toString] }
  unless out.exitCode == 0 do throw (IO.userError s!"sha256sum fails: {out.stderr}")
  return (out.stdout.splitOn " ").headD ""

/-- Assembles the text `asm` with `as`, links it with `ld -static` and runs the executable once,
in a new temporary directory. -/
def run (asm : String) : IO Run := IO.FS.withTempDir fun dir => do
  let source := dir / "program.s"
  let object := dir / "program.o"
  let image := dir / "program"
  IO.FS.writeFile source asm
  let tool (cmd : String) (args : Array String) : IO Unit := do
    let out ← IO.Process.output { cmd, args }
    unless out.exitCode == 0 do
      throw (IO.userError s!"{cmd} fails with status {out.exitCode}: {out.stderr}")
  tool "as" #["--64", "-o", object.toString, source.toString]
  tool "ld" #["-static", "-o", image.toString, object.toString]
  let out ← IO.Process.output { cmd := image.toString }
  return { text := ← sha256 source, image := ← sha256 image, status := out.exitCode }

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
entry that calls `g` at `lits`, once (`run`), and when it exits with status `1` adds the axiom
`name : Exits image tp 1`, with the SHA-256 `image` of the executable, and the hashes and the call
in its docstring. Status `0` refutes the proposition and is an error tagged `CertiLean.refuted`;
any other status (a trap, a signal) is an error too; no axiom is added then. This is the only
function that adds the axiom of a run, so no axiom is added without a run with status `1`. -/
def observe (name tp g : Name) (lits : Array Expr) : MetaM Run := do
  let r ← run (text (← program tp))
  if r.status == 0 then
    throwError (MessageData.tagged `CertiLean.refuted m!"certified_decide +native: the \
      proposition is false: the executable of the verified compiler's assembly {tp} of its \
      decision function {g} exits with status 0 (SHA-256 {r.image})")
  unless r.status == 1 do
    throwError "certified_decide +native: the executable of {tp} exits with status \
      {r.status}, not 0 or 1 (SHA-256 {r.image})"
  let type := mkApp3 (mkConst ``Exits) (mkStrLit r.image) (mkConst tp) (mkNatLit 1)
  addDecl (.axiomDecl { name, levelParams := [], type, isUnsafe := false })
  let call ← ppExpr (mkAppN (mkConst g) lits)
  addDocStringCore name s!"**Observed** (one run, trusted): the x86-64 executable with SHA-256 \
    `{r.image}`, assembled by `as` and linked by `ld -static` from the text with SHA-256 \
    `{r.text}` that `Native.text` prints for `{tp}`, the entry that calls `{call}`, exited with \
    status 1."
  return r

end CertiLean.Native

namespace CertiLean.Tactic.Decide

open Lean Meta Elab Term Tactic
open CertiLean.Tactic.Certify

/-- A proof of `p` from one run of the executable of the verified compiler's assembly of the C
function of its decision function (`CertiLean.Native`), or an error that says why there is none.
`links` bounds the imported functions linked into the C file. -/
def nativeProof (cfg : Config) (p inst : Expr) : TermElabM Expr := do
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
      throwError "certified_decide +native: certify gives the decision function {g} no level-3 \
        claim: {brief cfg.verbose (certified.totalReason?.getD "no reason given")}"
    let start ← IO.getNumHeartbeats
    let errorCount : CoreM Nat :=
      return ((← Core.getMessageLog).toList.filter (·.severity == .error)).length
    let errors ← errorCount
    Native.witness g lits
    let ns := g ++ `native
    if (← errorCount) > errors || !(← getEnv).contains (ns ++ `computes) then
      throwError "certified_decide +native: computes_witness fails at the decision function {g} \
        (its errors are above)"
    let skipped := (← IO.getNumHeartbeats) - start
    withTheReader Core.Context (fun c => { c with initHeartbeats := c.initHeartbeats + skipped }) do
    let observed := ns ++ `observed
    let r ← Native.observe observed (ns ++ `tp) g lits
    return mkAppN (mkConst ``Native.of_exits)
      #[p, inst, mkStrLit r.image, mkConst (ns ++ `tp), mkConst (ns ++ `computes),
        mkConst observed]
  finally
    unlinkCallees linked

/-- `certified_decide +native`: prove the goal from one run of the executable of CompCert4Lean's
x86-64 assembly of the certified C function of its decision function (`nativeProof`); the proof
depends on the axiom `<root>.native.observed` of that run, its one trusted statement beyond
`propext`, `Classical.choice` and `Quot.sound`. Without `+native`, the elaborator of
`CertiLean.Tactic.Decide` runs. With it, an error of this elaborator is reported as is
(`no_fallback`). -/
@[tactic certifiedDecide, no_fallback] def evalNativeDecide : Tactic := fun stx => do
  let cfg ← elabConfig stx[1]
  unless cfg.native do throwUnsupportedSyntax
  if cfg.fast || cfg.complete then
    throwError "certified_decide: `+native` goes with neither `+fast` nor `+complete`"
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    let (p, inst) ← goalProposition expectedType
    nativeProof cfg p inst

end CertiLean.Tactic.Decide

#assert_axioms prefix CertiLean.Native
