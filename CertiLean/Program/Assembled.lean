/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Assemble

/-!
# The assembled program as a value

`Program.assembled` is the CompCert program input that `Program.assemble`
builds from given helper declarations, header, lowered unit and string order,
written without the checks of `assemble`. `assemble_eq_ok` shows that
`assemble` returns it once the helpers are the context's, the definition
names are duplicate-free and every direct call of a function whose prototype the lowering drops
names a definition, so a certificate can name the program without having
the kernel run the assembly; `nodup_of_prelude` splits that duplicate-freedom
into the prelude part (helpers and header, fixed by the configuration) and the
part owned by the lowered unit. Both drop the lowered external declarations that the header
repeats (`withoutRepeatedDeclarations`).
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318

/-- The program input `assemble` builds, without its checks. -/
def assembled (helpers : List (Clight.Ident × Clight.GlobDef))
    (header : HeaderBoundary) (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals) (main : Clight.Ident) :
    Clight.ProgramInput where
  compositeTypes := header.compositeTypes
  definitions := helpers ++ strings.ordered ++ header.definitions ++
    withoutRepeatedDeclarations header.definitions lowered.definitions
  publicNames :=
    (helpers.map Prod.fst ++ header.publicInDefinitionOrder ++
      lowered.publicNames.reverse).reverse
  main := main

/-- A successful assembly returns `assembled` with the helpers of its context. -/
theorem eq_assembled_of_assemble {context : ToClight.Context} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit} {strings : StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident} {program : Clight.ProgramInput}
    {helpers : List (Clight.Ident × Clight.GlobDef)}
    (helperEq : helperDefinitions context = .ok helpers)
    (programEq : assemble context header lowered strings main = .ok program) :
    program = assembled helpers header lowered strings main := by
  unfold assemble at programEq
  simp only [helperEq, Bind.bind, Except.bind] at programEq
  split at programEq
  · exact (Except.ok.inj programEq).symm
  · contradiction

/--
`assemble` returns `assembled` when the helpers are the context's, the names of its definitions
are distinct and every direct lowered call of one of `headerFunctionIdentifiers context` names a
definition of the helpers, the string globals, the header or the lowered unit.
-/
theorem assemble_eq_ok {context : ToClight.Context}
    {helpers : List (Clight.Ident × Clight.GlobDef)} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit}
    {strings : StringGlobalOrder lowered.stringGlobals} {main : Clight.Ident}
    (helpers_eq : helperDefinitions context = .ok helpers)
    (nodup :
      ((helpers ++ strings.ordered ++ header.definitions ++
        withoutRepeatedDeclarations header.definitions lowered.definitions).map Prod.fst).Nodup)
    (resolved :
      unresolvedHeaderCallees context lowered.definitions
        (helpers ++ strings.ordered ++ header.definitions ++ lowered.definitions) = []) :
    assemble context header lowered strings main =
      .ok (assembled helpers header lowered strings main) := by
  unfold assemble
  simp only [helpers_eq, Bind.bind, Except.bind, nodup,
    unresolvedHeaderCallees_withoutRepeatedDeclarations resolved, and_self, dite_true]
  rfl

/-- Every lowered definition is a definition of the assembled program. -/
theorem mem_assembled_of_mem_lowered
    {helpers : List (Clight.Ident × Clight.GlobDef)} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit}
    {strings : StringGlobalOrder lowered.stringGlobals} {main : Clight.Ident}
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ lowered.definitions) :
    definition ∈ (assembled helpers header lowered strings main).definitions :=
  (mem_or_mem_withoutRepeatedDeclarations member).elim
    (fun headerMember => List.mem_append_left _ (List.mem_append_right _ headerMember))
    (List.mem_append_right _)

/--
The definition names of the assembled program are distinct when the prelude
names (helpers, then header) are distinct, the names of the string globals and
lowered definitions are distinct, and no name is in both groups. The lowered definitions that
the header repeats are dropped (`withoutRepeatedDeclarations`), which keeps the names distinct.
-/
theorem nodup_of_prelude {helpers strings headerDefinitions definitions :
      List (Clight.Ident × Clight.GlobDef)}
    (prelude : ((helpers ++ headerDefinitions).map Prod.fst).Nodup)
    (own : ((strings ++ definitions).map Prod.fst).Nodup)
    (disjoint :
      ∀ name ∈ (strings ++ definitions).map Prod.fst,
        name ∉ (helpers ++ headerDefinitions).map Prod.fst) :
    ((helpers ++ strings ++ headerDefinitions ++
      withoutRepeatedDeclarations headerDefinitions definitions).map Prod.fst).Nodup := by
  refine (((withoutRepeatedDeclarations_sublist headerDefinitions definitions).append_left
    (helpers ++ strings ++ headerDefinitions)).map Prod.fst).nodup ?_
  have perm :
      ((helpers ++ headerDefinitions) ++ (strings ++ definitions)).Perm
        (helpers ++ strings ++ headerDefinitions ++ definitions) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left helpers ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm_assoc headerDefinitions strings definitions)
  refine (perm.map Prod.fst).nodup_iff.mp ?_
  rw [List.map_append, List.nodup_append]
  refine ⟨prelude, own, ?_⟩
  intro left leftMember right rightMember same
  subst same
  exact disjoint left rightMember leftMember

end CertiLean.EmitC.Program
