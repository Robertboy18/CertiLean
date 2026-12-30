/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.KernelForm
import all CertiLean.ToClight.KernelForm

/-! # Checking the emitted functions in parts

Lowering a function can allocate string globals. A later part must start
with the table produced by the preceding part, even across declarations
which emit no definition. Both equations are checked on the original input.
For an individual large declaration, we can instead check emission and
lowering independently. The surface definition connects the two proofs.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CertiLean.EmitC

/-- The string table left by the last lowered function, or the incoming table. -/
def stringsAfter (initial : ToClight.StringTable) (fs : List FunctionEvaluation) :
    ToClight.StringTable :=
  fs.foldl (fun _ f => f.lowered.stringTable) initial

/-- Compose successful runs of `evaluateFunctions`, threading precisely
the string table reached by the first run. -/
theorem evaluateFunctions_append {ctx : ToClight.Context} {base : Direct.Context}
    {xs ys : List (Decl .impure)} {initial : ToClight.StringTable}
    {prefixFns suffixFns : List FunctionEvaluation}
    (left : evaluateFunctions ctx base xs initial = .ok prefixFns)
    (right : evaluateFunctions ctx base ys (stringsAfter initial prefixFns) = .ok suffixFns) :
    evaluateFunctions ctx base (xs ++ ys) initial = .ok (prefixFns ++ suffixFns) := by
  induction xs generalizing initial prefixFns with
  | nil =>
    simp only [evaluateFunctions, Except.ok.injEq] at left
    subst prefixFns
    exact right
  | cons d ds ih =>
    rw [List.cons_append, evaluateFunctions]
    rw [evaluateFunctions] at left
    cases emit : Direct.emitFunctionDefinition base d with
    | error err => simp [emit] at left
    | ok defn =>
      cases defn with
      | none =>
        simp only [emit] at left ⊢
        exact ih left right
      | some defn =>
        cases lower : ToClight.lowerFunction ctx defn initial with
        | error err => simp [emit, lower] at left
        | ok lowered =>
          cases rest : evaluateFunctions ctx base ds lowered.stringTable with
          | error err => simp [emit, lower, rest] at left
          | ok fs =>
            simp only [emit, lower, rest, Except.ok.injEq] at left
            subst prefixFns
            have tail := ih rest right
            simp only [lower, tail, List.cons_append]

attribute [local instance high] Utf8.Name.bytesBEq in
/-- Locate the first declaration of the right part. A declaration can
be skipped, so this index need not be the number of lowered functions.
A poor choice of index cannot invalidate the theorem below. -/
def declarationCut (ds : List (Decl .impure)) (fs : List FunctionEvaluation) (n : Nat) : Nat :=
  match fs[n]? with
  | none => ds.length
  | some f => ds.findIdx fun d => d.name == f.declaration.name

/-- The kernel may check two smaller equations in place of one. Their
declarations and expected results concatenate to the complete original
lists. No assumption about the correspondence at the cut is needed. -/
theorem evaluateFunctionsInKernel_split (ctx : ToClight.Context) (base : Direct.Context)
    (ds : List (Decl .impure)) (initial : ToClight.StringTable)
    (fs : List FunctionEvaluation) (n : Nat)
    (left : evaluateFunctionsInKernel ctx base (ds.take (declarationCut ds fs n)) initial =
      .ok (fs.take n))
    (right : evaluateFunctionsInKernel ctx base (ds.drop (declarationCut ds fs n))
      (stringsAfter initial (fs.take n)) = .ok (fs.drop n)) :
    evaluateFunctionsInKernel ctx base ds initial = .ok fs := by
  rw [evaluateFunctionsInKernel_eq] at left right ⊢
  simpa only [List.take_append_drop] using evaluateFunctions_append left right

/-- The boundary between emitting one definition and lowering it to Clight. -/
abbrev Emission := Decl .impure × Surface.FunctionDefinition

/-- Keep all emitted definitions in order, with their original declarations.
A skipped declaration contributes no definition. Errors reject the check. -/
def emissions (base : Direct.Context) : List (Decl .impure) → Option (List Emission)
  | [] => some []
  | d :: ds => do
      match ← (Direct.emitFunctionDefinition base d).toOption with
      | none => emissions base ds
      | some f => return (d, f) :: (← emissions base ds)

/-- Check the lowered body and the string tables in the result. -/
def lowerEmissions (ctx : ToClight.Context) :
    List Emission → ToClight.StringTable → Option (List FunctionEvaluation)
  | [], _ => some []
  | (decl, defn) :: rest, start => do
      let lowered ← (ToClight.lowerFunction ctx defn start).toOption
      let tail ← lowerEmissions ctx rest lowered.stringTable
      return ⟨decl, defn, start, lowered⟩ :: tail

/-- Use the structurally recursive lowering functions in the kernel. -/
kernel_form lowerEmissionsInKernel : lowerEmissions using
  ToClight.ofType.structural_eq,
  ToClight.lowerExpr.structural_eq, ToClight.lowerExprList.structural_eq,
  ToClight.lowerLValue.structural_eq, ToClight.lowerStatements.structural_eq

/-- Compose the two checks even across skipped declarations. -/
theorem evaluateFunctions_of_emissions {ctx : ToClight.Context} {base : Direct.Context}
    {ds : List (Decl .impure)} {initial : ToClight.StringTable} {fs : List FunctionEvaluation}
    {pieces : List Emission} (emit : emissions base ds = some pieces)
    (lower : lowerEmissions ctx pieces initial = some fs) :
    evaluateFunctions ctx base ds initial = .ok fs := by
  induction ds generalizing initial fs pieces with
  | nil =>
    cases emit
    cases lower
    rfl
  | cons d ds ih =>
    rw [emissions] at emit
    rw [evaluateFunctions]
    rcases produced : Direct.emitFunctionDefinition base d with error | _ | definition
    · simp [Except.toOption, produced] at emit
    · simp [Except.toOption, produced] at emit
      exact ih emit lower
    · cases more : emissions base ds with
      | none => simp [Except.toOption, produced, more] at emit
      | some tail =>
        simp [Except.toOption, produced, more] at emit
        subst pieces
        rw [lowerEmissions] at lower
        cases lowered : ToClight.lowerFunction ctx definition initial with
        | error => simp [Except.toOption, lowered] at lower
        | ok body =>
          cases other : lowerEmissions ctx tail body.stringTable with
          | none => simp [Except.toOption, lowered, other] at lower
          | some rest =>
            simp [Except.toOption, lowered, other] at lower
            subst fs
            simp only [lowered, ih more other]

/-- Every intermediate pair is read from the proposed output and checked
against the actual input. The proof concludes the ordinary stage equation. -/
theorem evaluateFunctionsInKernel_of_pair (ctx : ToClight.Context) (base : Direct.Context)
    (ds : List (Decl .impure)) (initial : ToClight.StringTable) (fs : List FunctionEvaluation)
    (emit : emissions base ds = some (fs.map fun f => (f.declaration, f.definition)))
    (lower : lowerEmissionsInKernel ctx (fs.map fun f => (f.declaration, f.definition)) initial =
      some fs) : evaluateFunctionsInKernel ctx base ds initial = .ok fs := by
  rw [evaluateFunctionsInKernel_eq]
  rw [lowerEmissionsInKernel_eq] at lower
  exact evaluateFunctions_of_emissions emit lower

end CertiLean.EndToEnd
