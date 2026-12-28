/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Presented
public import CertiLean.EndToEnd.Closing.Once.Place
import all CertiLean.Tactic.Certify.TargetWord.Header

/-! # Checking the word table

A single list equality checks the function map. A second checks every
available external in the direct context against the actual program.
Neither check needs a decision procedure for equality of C functions.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- Compare an existing definition against its table entry. An unmapped
name stays unmapped. -/
def expected (f : Name) (fn : Option Clight.Function) : Option Clight.Function :=
  fn.bind fun _ => Header.headerFunctions LP64ClightContext.sourceIdentifier f

/-- Every successful lookup in a matching map is an actual header definition. -/
private theorem link {f : Name} {fn : Clight.Function} (ok : some fn = expected f (some fn)) :
    Header.HeaderLink f fn :=
  Header.HeaderLink.of_headerFunctions LP64ClightContext.sourceIdentifier_injective ok.symm

/-- Check the finite subset of the function map needed for word steps. -/
theorem checked {functions : Name → Option Clight.Function}
    (ok : wordNames.map functions = wordNames.map fun f => expected f (functions f)) :
    Linked functions := by
  intro f mem fn found
  have h := List.map_eq_map_iff.mp ok f mem
  rw [found] at h
  exact link h

/-- No declaration at this name gives no obligation. A present definition
must use all its parameters and return the word type indicated by the row.
The outer option distinguishes an invalid entry from an absent one. -/
def visit (p : CheckedProgram) (ctx : Direct.Context) (f : Name) :
    Option (Option Clight.Function) :=
  match Direct.requireFunction ctx f with
  | .error _ => some none
  | .ok info =>
    match info.callMode with
    | .ordinary => none
    | .inlineExtern _ => some none
    | .standardExtern sym =>
      match LP64ClightContext.context.identifier sym with
      | none => some none
      | some id =>
        match p.input.definitions.lookup id with
        | none | some (.variable _) => some none
        | some (.function (.external ..)) => none
        | some (.function (.internal fn)) =>
          if info.signature.params.toList.all (fun x => !DroppedParameter x) then
            if info.resultType.toOption = CallResultType.externType? f then some (some fn)
            else none
          else none

/-- Check the symbols, dropped arguments, result types and bodies before
reusing a portable certificate for target words. -/
theorem supported {p : CheckedProgram} {ctx : Direct.Context}
    (ok : wordNames.map (visit p ctx) =
      wordNames.map fun f => some (expected f (visit p ctx f).join)) : Supports p ctx where
  external f mem info get mode := by
    have h := List.map_eq_map_iff.mp ok f mem
    simp only [visit, get, mode] at h
    contradiction
  site c mem := by
    have h := List.map_eq_map_iff.mp ok c.name mem
    have located := lookup_of_mem c.definitionNamesNodup c.member
    simp only [visit, c.infoRequired, c.callMode, c.identifierResolution, located,
      c.infoResult] at h
    cases body : c.fundef with
    | external => simp only [body] at h; contradiction
    | internal fn =>
      rw [body] at h
      dsimp only at h
      split at h
      · rename_i present
        split at h
        · rename_i result
          refine ⟨⟨fn, body, link (Option.some.inj h)⟩, ?_, ?_⟩
          · rw [c.parameters_eq]
            intro p mem
            simpa using List.all_eq_true.mp present p mem
          · rw [CallResultType.checkExtern, Bool.and_eq_true]
            refine ⟨rfl, ?_⟩
            change some c.resultSurfaceType = CallResultType.externType? c.name at result
            rw [← result]
            have emit := c.resultEmission
            unfold Direct.ofImpureType at emit
            split at emit
            · rename_i ty typed
              cases emit
              exact decide_eq_true typed
            · contradiction
        · contradiction
      · contradiction

end CertiLean.EndToEnd.CellReplay.SizeWord
