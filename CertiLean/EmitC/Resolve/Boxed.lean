/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EmitC.Resolve

/-!
# Detect boxed entries from resolved names

The resolver sets the boxed-entry flag from the signature name. This invariant
survives adding local and imported signatures, reversing the table and looking
up a callable function. It allows a checker to distinguish the calling
conventions without repeating table lookup for every join point.
-/

@[expose] public section

namespace CertiLean.EmitC.Resolve

open Lean Lean.Compiler.LCNF

/-- Every successfully resolved signature has the flag of its name. -/
private theorem info_boxed {env : EmitEnvironment} {here : Bool} {s : Signature .impure}
    {i : Direct.FunctionInfo} (ok : functionInfo env here s = .ok i) :
    i.boxedName = endsInBoxed i.signature.name := by
  simp only [functionInfo, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rfl

/-- Every entry in the table has the flag of its signature name. -/
private def Flags (xs : List Direct.FunctionInfo) : Prop :=
  ∀ i ∈ xs, i.boxedName = endsInBoxed i.signature.name

/-- Resolving another group of signatures preserves the flag invariant. -/
private theorem add_flags {env : EmitEnvironment} {here : Bool} {ss : List (Signature .impure)}
    {before after : List Direct.FunctionInfo × KeyTrie Name Unit} (start : Flags before.1)
    (ok : addSignatures env here ss before = .ok after) : Flags after.1 := by
  induction ss generalizing before with
  | nil => cases ok; exact start
  | cons s ss ih =>
    obtain ⟨entries, seen⟩ := before
    simp only [addSignatures, Bind.bind, Except.bind] at ok
    split at ok <;> try contradiction
    rename_i info resolved
    split at ok
    · contradiction
    · refine ih ?_ ok
      intro i hi
      rcases List.mem_cons.mp hi with eq | rest
      · exact eq ▸ info_boxed resolved
      · exact start _ rest

/-- The flag is preserved by the two groups of signatures and final reversal. -/
private theorem table_flags (section' : FunctionSection) : Flags section'.functions.entries := by
  have ok := section'.functions_eq
  simp only [resolveFunctionTable, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok <;> try contradiction
  rename_i first localOK
  split at ok <;> try contradiction
  rename_i last others
  have start : Flags [] := by intro _ h; cases h
  have h := add_flags (add_flags start localOK) others
  intro i hi
  rw [← Except.ok.inj ok] at hi
  exact h i (List.mem_reverse.mp hi)

/-- An entry returned by the resolver uses the boxed convention exactly when
the compiler marked the declaration's name as boxed. -/
theorem FunctionSection.boxedName {section' : FunctionSection} {runtime : RuntimeBoundary}
    {n : Name} {i : Direct.FunctionInfo}
    (ok : Direct.requireFunction (section'.context runtime) n = .ok i) :
    i.boxedName = endsInBoxed n := by
  simp only [Direct.requireFunction, context_functionInfo, FunctionTable.lookup] at ok
  split at ok <;> try contradiction
  rename_i found lookup
  split at ok <;> try contradiction
  rename_i same
  cases ok
  rw [table_flags section' _ (List.mem_of_find?_eq_some lookup), same]

end CertiLean.EmitC.Resolve
