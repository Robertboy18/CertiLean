/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import CertiLean.Simulation.Concrete.Heap.Reset.HeldNested

/-!
# The check of the field reads of a holder before its reset block

The body of a `resetjp` of a nested field update reads fields of a holder local, then declares the
reset block of the holder. These are the executable pieces that find that shape, with their
soundness, for every code:

* `holderBlock? code`: the `let`s at the head of `code` and the join point after them
  (`holderBlock?_some`).
* `holderReadIndex declaration`: the position that a field read reads.
* `holderReadsChecked x masked lets`: the `let`s read fields of `x` at object types into fresh
  locals, so they are a `HolderReads` (`holderReadsChecked_sound`).
* `reorderedIndices masked indices reordered`: the indices of `masked` in the order `reordered`.
* `ResetPositions.of_perm`: the positions of a reset object at the reads in another order.
* `HolderFields.of_shaped`: a local with known constructor layouts, all with `count` object fields,
  has `HolderFields` at `count`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout)

/-- `holderBlock? code`: the `let`s at the head of `code` and the join point declaration and the
code after them, when the first other code is a join point declaration; otherwise `none`. -/
def holderBlock? : Code .impure → Option (List (LetDecl .impure) × FunDecl .impure × Code .impure)
  | .let declaration next =>
      (holderBlock? next).map fun found => (declaration :: found.1, found.2.1, found.2.2)
  | .jp decl next => some ([], decl, next)
  | _ => none

/-- `holderBlock?` is sound: the code it splits is its `let`s followed by its join point, for every
code. -/
theorem holderBlock?_some :
    ∀ {code : Code .impure} {lets : List (LetDecl .impure)} {decl : FunDecl .impure}
      {next : Code .impure},
      holderBlock? code = some (lets, decl, next) →
        code = lets.foldr (fun declaration code => .let declaration code) (.jp decl next)
  | .let declaration rest, lets, decl, next, found => by
      simp only [holderBlock?, Option.map_eq_some_iff] at found
      obtain ⟨⟨tailLets, tailDecl, tailNext⟩, tail, same⟩ := found
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rw [List.foldr_cons, ← holderBlock?_some tail]
  | .jp _ _, lets, decl, next, found => by
      simp only [holderBlock?, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      rfl
  | .fun .., _, _, _, found | .jmp .., _, _, _, found | .cases .., _, _, _, found
  | .return .., _, _, _, found | .unreach .., _, _, _, found | .oset .., _, _, _, found
  | .uset .., _, _, _, found | .sset .., _, _, _, found | .setTag .., _, _, _, found
  | .inc .., _, _, _, found | .dec .., _, _, _, found | .del .., _, _, _, found => by
      simp [holderBlock?] at found

/-- `holderReadIndex declaration`: the position `i` of a field read `let y := x.i`, else `0`. -/
def holderReadIndex (declaration : LetDecl .impure) : Nat :=
  match declaration.value with
  | .oproj index _ => index
  | _ => 0

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `holderReadsChecked x masked lets`: each `let` of `lets` reads a field of `x` at an object type
into a local other than `x` and the locals read before it, starting from `masked`. The locals are
compared by the UTF-8 bytes of their names. -/
def holderReadsChecked (x : FVarId) : List FVarId → List (LetDecl .impure) → Bool
  | _, [] => true
  | masked, declaration :: lets =>
      (match declaration.value with
        | .oproj _ objectId => objectId == x
        | _ => false) &&
        Direct.isObjectType declaration.type && x != declaration.fvarId &&
        masked.all (· != declaration.fvarId) &&
        holderReadsChecked x (declaration.fvarId :: masked) lets

/-- `holderReadsChecked` is sound: `let`s that pass it from `masked` are a `HolderReads` of `x`
from the pairs of their locals and positions followed by `released`, from `masked` and `indices`,
to `released`, their locals in reverse order before `masked`, and their positions in reverse order
before `indices`, for every local, pairs, locals, indices and list of `let`s. -/
theorem holderReadsChecked_sound {x : FVarId} {released : List (FVarId × Nat)} :
    ∀ {masked : List FVarId} {indices : List Nat} {lets : List (LetDecl .impure)},
      holderReadsChecked x masked lets = true →
        HolderReads x lets (lets.map (fun declaration => (declaration.fvarId,
            holderReadIndex declaration)) ++ released) masked indices released
          ((lets.map (·.fvarId)).reverse ++ masked) ((lets.map holderReadIndex).reverse ++ indices)
  | masked, indices, [], _ => by
      simp only [List.map_nil, List.nil_append, List.reverse_nil]
      exact .nil
  | masked, indices, declaration :: lets, checked => by
      simp only [holderReadsChecked, Bool.and_eq_true] at checked
      obtain ⟨⟨⟨⟨shape, objectType⟩, xFresh⟩, maskedFresh⟩, rest⟩ := checked
      have distinct : ∀ {left right : FVarId}, (left != right) = true → left.name ≠ right.name := by
        intro ⟨left⟩ ⟨right⟩ different same
        simp only at same
        subst same
        simp at different
      have valueShape : declaration.value = .oproj (holderReadIndex declaration) x := by
        unfold holderReadIndex
        split at shape
        · rename_i index objectId same
          simp only [beq_iff_eq] at shape
          subst shape
          rw [same]
        · cases shape
      have tail := holderReadsChecked_sound (released := released)
        (masked := declaration.fvarId :: masked) (indices := holderReadIndex declaration :: indices)
        rest
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      exact .read valueShape objectType
        ⟨distinct xFresh, fun other member =>
          distinct (List.all_eq_true.mp maskedFresh other member)⟩
        tail

end ByteComparisons

/-- `reorderedIndices masked indices reordered`: for each local of `reordered`, the index paired
with it in `masked.zip indices`, so that `reordered` at these indices is a reordering of `masked`
at `indices` when `reordered` is a reordering of `masked` without repeats. -/
def reorderedIndices (masked : List FVarId) (indices : List Nat) (reordered : List FVarId) :
    List Nat :=
  reordered.map fun id => (((masked.zip indices).find? (·.1 == id)).map (·.2)).getD 0

/-- `reorderedIndices` has one index per local of the reordering, for every list. -/
theorem length_reorderedIndices (masked : List FVarId) (indices : List Nat)
    (reordered : List FVarId) :
    (reorderedIndices masked indices reordered).length = reordered.length := by
  simp [reorderedIndices]

/-- Two lists of the same length have the same images under `f` and `g` exactly when every pair
of their zip has the same images, for every pair of lists and functions. -/
theorem map_eq_map_iff_forall_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {left : List α} {right : List β}, left.length = right.length →
      (left.map f = right.map g ↔ ∀ pair ∈ left.zip right, f pair.1 = g pair.2)
  | [], [], _ => by simp
  | [], _ :: _, lengths => nomatch lengths
  | _ :: _, [], lengths => nomatch lengths
  | head :: left, other :: right, lengths => by
    simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp]
    rw [map_eq_map_iff_forall_zip (by simpa using lengths)]

/-- The positions of a reset object do not depend on the order of the reads: a reordering
`masked'` at `indices'` of the pairs of `masked` at `indices`, both of the same lengths, keeps
`ResetPositions`, for every local, pairs, lists and state. -/
theorem ResetPositions.of_perm {x : FVarId} {released : List (FVarId × Nat)}
    {masked masked' : List FVarId} {indices indices' : List Nat}
    {state : CertiLean.Runtime.State} (holds : ResetPositions x released masked indices state)
    (lengths : masked.length = indices.length) (lengths' : masked'.length = indices'.length)
    (perm : (masked'.zip indices').Perm (masked.zip indices)) :
    ResetPositions x released masked' indices' state := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, reads,
    positions⟩ := holds
  refine ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, ?_, ?_⟩
  · exact (map_eq_map_iff_forall_zip lengths').mpr fun pair member =>
      (map_eq_map_iff_forall_zip lengths).mp reads pair (perm.mem_iff.mp member)
  · have reordered := perm.map Prod.snd
    rw [List.map_snd_zip (Nat.le_of_eq lengths'.symm),
      List.map_snd_zip (Nat.le_of_eq lengths.symm)] at reordered
    exact (reordered.append_left _).trans positions

/-- Two reads in swapped order are an instance of the premises of `ResetPositions.of_perm`. -/
example {x a b : FVarId} {released : List (FVarId × Nat)} {state : CertiLean.Runtime.State}
    (holds : ResetPositions x released [a, b] [0, 1] state) :
    ResetPositions x released [b, a] [1, 0] state :=
  holds.of_perm rfl rfl (.swap _ _ _)

/-- A local whose value has known layouts `ResetFieldsShaped shapes`, at the pair
`(x, layouts)` of `shapes` whose layouts all have `count` object fields, has `HolderFields x
count`, for every list of shapes, local, layouts, count and state: the object it reads matches
one of the layouts. -/
theorem HolderFields.of_shaped {shapes : List (FVarId × List ConstructorLayout)} {x : FVarId}
    {layouts : List ConstructorLayout} {count : Nat} {state : CertiLean.Runtime.State}
    (shaped : ResetFieldsShaped shapes state) (member : (x, layouts) ∈ shapes)
    (sized : ∀ layout ∈ layouts, layout.objectFields = count) : HolderFields x count state := by
  intro cell read object lookup
  obtain ⟨layout, layoutMember, _, fields, usizeFields, scalarBytes, payload, length, _⟩ :=
    shaped _ member cell object read lookup
  exact ⟨fields, usizeFields, scalarBytes, payload, length.trans (sized layout layoutMember)⟩

/-- One local with no layouts in an empty state is an instance of the premises of
`HolderFields.of_shaped`, at the count `0`. -/
example (x : FVarId) : HolderFields x 0 CertiLean.Runtime.State.empty :=
  HolderFields.of_shaped (shapes := [(x, [])]) (layouts := [])
    (by intro _ _ _ _ read; cases read) (List.mem_singleton_self _) (fun _ member => nomatch member)

end CertiLean.CompCert.V318.Concrete.Runtime
