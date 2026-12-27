/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Inversion
public import CertiLean.Simulation.Lexical.Spine

/-!
# The emitted blocks of a lexical spine

`Direct.emitCode` emits a code as one C block: the declarations of its declaration spine
(`Direct.declareVariables`), its basic block and one label per join on the spine
(`Direct.emitJoinPoints`). The spine ends at a `cases`, a `return`, a jump, `unreachable` or a
tail call. Every join body and every `cases` alternative is emitted by `Direct.emitCode` again,
as a block nested in the first one, so a join declared inside a `cases` alternative or a join body
is declared on the spine of a nested block, not on the spine of the function body.

* `BlockPosition context root block code`: `code` is a point of the declaration spine of `block`,
  and `block` is an emitted block of `root`: `root` itself, the body of a join at a point of the
  spine of an emitted block, or an alternative of a `cases` at a point of the spine of an emitted
  block;
* `BlockPosition.declaredJoinOnSpine`: a join at a point of the spine of `block` is declared on
  the spine of `block` (`DeclaredJoinOnSpine`);
* `CodeJoinFree.of_isTailCall`: the code after a tail call declares no join;
* `LexicalSpine.blockPosition`: every join that the lexical history at a point of the spine at
  `root` declares is at a point of the spine of an emitted block of `root.body`.

All results hold for every function body, wherever its joins are declared.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

/--
`BlockPosition context root block code`: `code` is a point of the declaration spine of `block`
(the spine that `Direct.declareVariables` traverses), and `block` is a code that `Direct.emitCode`
emits as a block inside the emission of `root`: `root` itself, the body of a join declared at a
point of the spine of such a block, or an alternative of a `cases` at a point of the spine of such
a block.
-/
inductive BlockPosition (context : Direct.Context) (root : Code .impure) :
    Code .impure → Code .impure → Prop where
  | root : BlockPosition context root root root
  | joinBody {block : Code .impure} {declaration : FunDecl .impure} {next : Code .impure} :
      BlockPosition context root block (.jp declaration next) →
        BlockPosition context root declaration.value declaration.value
  | alternative {block : Code .impure} {caseInfo : Cases .impure} {alt : Alt .impure} :
      BlockPosition context root block (.cases caseInfo) → alt ∈ caseInfo.alts.toList →
        BlockPosition context root alt.getCode alt.getCode
  | joinNext {block : Code .impure} {declaration : FunDecl .impure} {next : Code .impure} :
      BlockPosition context root block (.jp declaration next) →
        BlockPosition context root block next
  | letNext {block : Code .impure} {declaration : LetDecl .impure} {next : Code .impure} :
      BlockPosition context root block (.let declaration next) →
        ¬Direct.isTailCall context (.let declaration next) →
          BlockPosition context root block next
  | objectSetNext {block : Code .impure} {objectId : FVarId} {index : Nat} {value : Arg .impure}
      {next : Code .impure} :
      BlockPosition context root block (.oset objectId index value next) →
        BlockPosition context root block next
  | usizeSetNext {block : Code .impure} {objectId valueId : FVarId} {index : Nat}
      {next : Code .impure} :
      BlockPosition context root block (.uset objectId index valueId next) →
        BlockPosition context root block next
  | scalarSetNext {block : Code .impure} {objectId valueId : FVarId} {wordIndex offset : Nat}
      {type : Expr} {next : Code .impure} :
      BlockPosition context root block (.sset objectId wordIndex offset valueId type next) →
        BlockPosition context root block next
  | setTagNext {block : Code .impure} {objectId : FVarId} {tag : Nat} {next : Code .impure} :
      BlockPosition context root block (.setTag objectId tag next) →
        BlockPosition context root block next
  | incrementNext {block : Code .impure} {objectId : FVarId} {count : Nat}
      {check persistent : Bool} {next : Code .impure} :
      BlockPosition context root block (.inc objectId count check persistent next) →
        BlockPosition context root block next
  | decrementNext {block : Code .impure} {objectId : FVarId} {count : Nat}
      {check persistent : Bool} {objects : Option Nat} {next : Code .impure} :
      BlockPosition context root block (.dec objectId count check persistent objects next) →
        BlockPosition context root block next
  | deleteNext {block : Code .impure} {objectId : FVarId} {next : Code .impure} :
      BlockPosition context root block (.del objectId next) →
        BlockPosition context root block next

namespace BlockPosition

/-- A join declared on the spine of a point `code` of the spine of `block` is declared on the
spine of `block`. -/
theorem spine {context : Direct.Context} {root block code : Code .impure}
    {target : FunDecl .impure} (position : BlockPosition context root block code)
    (declared : DeclaredJoinOnSpine context target code) :
    DeclaredJoinOnSpine context target block := by
  induction position with
  | root => exact declared
  | joinBody _ _ => exact declared
  | alternative _ _ _ => exact declared
  | joinNext _ ih => exact ih (.joinNext _ _ declared)
  | letNext _ notTail ih => exact ih (.letNext _ _ notTail declared)
  | objectSetNext _ ih => exact ih (.objectSetNext _ _ _ _ declared)
  | usizeSetNext _ ih => exact ih (.usizeSetNext _ _ _ _ declared)
  | scalarSetNext _ ih => exact ih (.scalarSetNext _ _ _ _ _ _ declared)
  | setTagNext _ ih => exact ih (.setTagNext _ _ _ declared)
  | incrementNext _ ih => exact ih (.incrementNext _ _ _ _ _ declared)
  | decrementNext _ ih => exact ih (.decrementNext _ _ _ _ _ _ declared)
  | deleteNext _ ih => exact ih (.deleteNext _ _ declared)

/-- A join at a point of the spine of `block` is declared on the spine of `block`. -/
theorem declaredJoinOnSpine {context : Direct.Context} {root block next : Code .impure}
    {declaration : FunDecl .impure}
    (position : BlockPosition context root block (.jp declaration next)) :
    DeclaredJoinOnSpine context declaration block :=
  position.spine (.head next)

end BlockPosition

/-- The code after a tail call declares no join: it is the `return` of the call's result. -/
theorem CodeJoinFree.of_isTailCall {context : Direct.Context} {declaration : LetDecl .impure}
    {next : Code .impure} (tail : Direct.isTailCall context (.let declaration next) = true) :
    CodeJoinFree next := by
  cases next <;> first | exact .returnValue | simp [Direct.isTailCall] at tail

namespace LexicalSpine

/--
**Every join of a lexical spine is on the spine of an emitted block.** Every join `declared`
that the history at a point of the lexical spine at `root` declares is at a point of the
declaration spine of an emitted block of `root.body` (`BlockPosition`), for every root body: a join
inside a `cases` alternative or a join body is on the spine of the block that the emitter makes of
that alternative or body, and the code after a tail call declares no join
(`CodeJoinFree.of_isTailCall`).
-/
theorem blockPosition
    {context : Direct.Context}
    {root : LexicalRoot}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine (some root) history code)
    {capture : Σ scope joins, JoinHistory globals limits scope joins}
    {declared : FunDecl .impure}
    (declares : history.Declares capture declared) :
    ∃ block next, BlockPosition context root.body block (.jp declared next) := by
  have invariant :
      ∀ {anchor : Option LexicalRoot} {scope : Scope} {joins : JoinEnv}
        {history : JoinHistory globals limits scope joins} {code : Code .impure},
        LexicalSpine anchor history code → anchor = some root →
          (∀ {capture : Σ scope joins, JoinHistory globals limits scope joins}
              {declared : FunDecl .impure},
              history.Declares capture declared →
                ∃ block next, BlockPosition context root.body block (.jp declared next)) ∧
            ((∃ block, BlockPosition context root.body block code) ∨ CodeJoinFree code) := by
    intro anchor scope joins history code spine
    induction spine with
    | unanchored =>
        intro anchor_eq
        cases anchor_eq
    | root _ =>
        intro anchor_eq
        cases anchor_eq
        exact
          ⟨fun declares => False.elim (JoinHistory.not_declares_empty_addParams _ declares),
            Or.inl ⟨_, .root⟩⟩
    | @letNext _ _ _ _ declaration next _ ih =>
        intro anchor_eq
        obtain ⟨declaresIn, located⟩ := ih anchor_eq
        refine ⟨fun declares => declaresIn declares, ?_⟩
        rcases located with ⟨block, position⟩ | joinFree
        · by_cases tail : Direct.isTailCall context (.let declaration next) = true
          · exact Or.inr (CodeJoinFree.of_isTailCall tail)
          · exact Or.inl ⟨block, .letNext position tail⟩
        · cases joinFree with
          | letDecl joinFree => exact Or.inr joinFree
    | @joinPointNext _ _ _ _ declaration next _ _ _ ih =>
        intro anchor_eq
        obtain ⟨declaresIn, located⟩ := ih anchor_eq
        rcases located with ⟨block, position⟩ | joinFree
        · refine ⟨?_, Or.inl ⟨block, .joinNext position⟩⟩
          intro capture declared declares
          rcases declares with ⟨_, declared_eq⟩ | declares
          · subst declared_eq
            exact ⟨block, next, position⟩
          · exact declaresIn declares
        · cases joinFree
    | joinPointBody _ ih =>
        intro anchor_eq
        obtain ⟨declaresIn, located⟩ := ih anchor_eq
        refine ⟨fun declares => declaresIn (JoinHistory.declares_addParams _ _ declares), ?_⟩
        rcases located with ⟨block, position⟩ | joinFree
        · exact Or.inl ⟨_, .joinBody position⟩
        · cases joinFree
    | casesSelected _ selection ih =>
        intro anchor_eq
        obtain ⟨declaresIn, located⟩ := ih anchor_eq
        refine ⟨fun declares => declaresIn declares, ?_⟩
        rcases located with ⟨block, position⟩ | joinFree
        · obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selection
          exact Or.inl ⟨_, .alternative position member⟩
        · exact Or.inr (joinFree.selected selection)
    | objectSetNext _ ih | usizeSetNext _ ih | scalarSetNext _ ih | setTagNext _ ih
    | incrementNext _ ih | decrementNext _ ih | deleteNext _ ih =>
        intro anchor_eq
        obtain ⟨declaresIn, located⟩ := ih anchor_eq
        refine ⟨fun declares => declaresIn declares, ?_⟩
        rcases located with ⟨block, position⟩ | joinFree
        · first
            | exact Or.inl ⟨block, .objectSetNext position⟩
            | exact Or.inl ⟨block, .usizeSetNext position⟩
            | exact Or.inl ⟨block, .scalarSetNext position⟩
            | exact Or.inl ⟨block, .setTagNext position⟩
            | exact Or.inl ⟨block, .incrementNext position⟩
            | exact Or.inl ⟨block, .decrementNext position⟩
            | exact Or.inl ⟨block, .deleteNext position⟩
        · cases joinFree
          rename_i joinFree
          exact Or.inr joinFree
  exact (invariant spine rfl).1 declares

end LexicalSpine

end CertiLean.EmitC.Simulation
