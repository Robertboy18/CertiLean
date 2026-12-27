/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Object
public import CertiLean.Simulation.Ground.Refines
public import CertiLean.Simulation.Ground.SourceCalls

/-!
# The closure functions of a ground value at the arities of the emitter

The source claim of a ground value that contains closures (`ToClight.GroundSource`) holds for every
`globals` that gives each closure function the arity of the map `functions` of the value
(`ToClight.FunctionsAgree`). This module discharges that premise for the globals of the body of
every input of the same recording: `bodyGlobals input.code (lineArity input.directContext)`, the
globals of the end-to-end claims (`CalleeReady.calleeBody`).

* `groundFunctionsCheck table entries`: every entry `(function, cFunction, n)` is a function of the
  function table `table` whose signature `signatureCheck` accepts and has `n` parameters.
* `functionsAgree_of_groundFunctionsCheck`: then the globals of a body at the arities `lineArity` of
  an emitter context whose functions are those of `table` agree with the map of the entries.
* `Input.groundFunctionsAgree_of_valid`: the same for an input whose recording has a valid
  evaluation with that function table.
* `GroundClaim` and `GroundClaim.of_refines`: the claim of a ground declaration, its refinement
  at every `globals` (so the initial-memory fact holds whether or not the recording has an input)
  and the agreement of the globals of the end-to-end claims of every input of the recording with
  the map of its closure functions; `GroundClaim.at_input`: so at those globals the refinement
  holds with that premise proved there.

It holds for every function table, entry list, context, body and input.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- `groundFunctionsCheck table entries`: every entry `(function, cFunction, n)` of `entries` is a
function of `table` whose signature `signatureCheck` accepts and has `n` parameters. -/
def groundFunctionsCheck (table : Resolve.FunctionTable) (entries : List (Name × String × Nat)) :
    Bool :=
  entries.all fun entry =>
    match table.lookup entry.1 with
    | some info => signatureCheck entry.1 info.signature && info.signature.params.size == entry.2.2
    | none => false

/-- The globals of a body at the arities `lineArity` of an emitter context whose functions are
those of `table` agree with the map of the entries that `groundFunctionsCheck table` accepts. -/
theorem functionsAgree_of_groundFunctionsCheck {context : Direct.Context}
    {table : Resolve.FunctionTable} (lookup_eq : context.functionInfo = table.lookup)
    {entries : List (Name × String × Nat)} (check : groundFunctionsCheck table entries = true)
    (code : Code .impure) :
    ToClight.FunctionsAgree (fun name => entries.lookup name)
      (bodyGlobals code (lineArity context)) := by
  intro function cFunction arity found
  have member : (function, cFunction, arity) ∈ entries := by
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    simp
  have each := List.all_eq_true.mp check _ member
  show lineArity context function = some arity
  unfold lineArity
  rw [lookup_eq]
  simp only at each
  split at each
  · next info lookup =>
      rw [lookup]
      simp only [Bool.and_eq_true, beq_iff_eq] at each
      simp only [each.1, each.2, ↓reduceIte]
  · cases each

/-- The globals `bodyGlobals input.code (lineArity input.directContext)` of the body of an input
whose recording has a valid evaluation `evaluation` agree with the map of the entries that
`groundFunctionsCheck` accepts on the function table of `evaluation`: the function table of the
input is that table (`Evaluation.Valid.functions_eq`), and the emitter context of the input
looks functions up in it. -/
theorem Input.groundFunctionsAgree_of_valid (input : Input) {cfg : Config} {recording : Recording}
    {evaluation : Evaluation} (same : input.recording = recording)
    (valid : evaluation.Valid cfg recording) {entries : List (Name × String × Nat)}
    (check : groundFunctionsCheck evaluation.functions entries = true) :
    ToClight.FunctionsAgree (fun name => entries.lookup name)
      (bodyGlobals input.code (lineArity input.directContext)) := by
  subst same
  have functions_eq : input.evaluation.functions = evaluation.functions :=
    Except.ok.inj (input.valid.functions_eq.symm.trans valid.functions_eq)
  rw [← functions_eq] at check
  exact functionsAgree_of_groundFunctionsCheck (context := input.directContext)
    (funext (Resolve.FunctionTable.indexed_eq _)) check input.code

/-- `GroundClaim program cName recording P name functions`: the pointer global `cName` of `program`
refines the impure body of `name` in the closed source semantics of `P` at every `globals`
(`ToClight.GroundRefines`: in the initial memory of `program`, which exists, the block of `cName`
holds at offset 0 a word that represents a ground value, which every run of the body returns when
`globals` agrees with `functions`), and, for every input of `recording`, the globals of the
end-to-end claims of the input give each closure function of `functions` its arity
(`ToClight.FunctionsAgree`), so the refinement has no open premise there (`GroundClaim.at_input`).
The first conjunct does not depend on an input: a recording with no input (no emitted function)
keeps the initial-memory fact. -/
def GroundClaim (program : CertiLean.CompCert.V318.Clight.ProgramInput) (cName : String)
    (recording : Recording) (P : List (Decl .impure)) (name : Name)
    (functions : Name → Option (String × Nat)) : Prop :=
  (∀ globals, ToClight.GroundRefines program cName globals P name functions) ∧
    ∀ input : Input, input.recording = recording →
      ToClight.FunctionsAgree functions (bodyGlobals input.code (lineArity input.directContext))

/-- The refinement at every `globals` and the agreement at the globals of the end-to-end claims of
every input of `recording` give `GroundClaim`. -/
theorem GroundClaim.of_refines {program : CertiLean.CompCert.V318.Clight.ProgramInput}
    {cName : String} {recording : Recording} {P : List (Decl .impure)} {name : Name}
    {functions : Name → Option (String × Nat)}
    (refines : ∀ globals, ToClight.GroundRefines program cName globals P name functions)
    (agree : ∀ input : Input, input.recording = recording →
      ToClight.FunctionsAgree functions (bodyGlobals input.code (lineArity input.directContext))) :
    GroundClaim program cName recording P name functions :=
  ⟨refines, agree⟩

/-- A ground claim at an input of its recording: the refinement at the globals of the end-to-end
claims of the input, and those globals give each closure function of `functions` its arity. -/
theorem GroundClaim.at_input {program : CertiLean.CompCert.V318.Clight.ProgramInput}
    {cName : String} {recording : Recording} {P : List (Decl .impure)} {name : Name}
    {functions : Name → Option (String × Nat)}
    (claim : GroundClaim program cName recording P name functions) (input : Input)
    (same : input.recording = recording) :
    ToClight.GroundRefines program cName (bodyGlobals input.code (lineArity input.directContext)) P
        name functions ∧
      ToClight.FunctionsAgree functions (bodyGlobals input.code (lineArity input.directContext)) :=
  ⟨claim.1 _, claim.2 input same⟩

end CertiLean.EndToEnd.Closing
