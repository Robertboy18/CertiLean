/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.HolderReadsCheck
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedValidate
public import CertiLean.Simulation.Concrete.Heap.HolderScalarReads

/-!
# The check of the field reads of a holder with scalar field reads

The field reads of the holder of an inner reset block may read scalar fields of it besides its
object fields (`HolderScalarReads`, Heap/HolderScalarReads.lean). These are the executable pieces
that check such reads, with their soundness, for every list of `let`s:

* `holderObjectReads lets`: the object field reads `let y := x.i` among `lets`, in order.
* `holderScalarReadsChecked x masked lets`: each `let` of `lets` reads a field of `x` into a local
  other than `x` and the object field locals read before it, an object field at an object type or
  a scalar field whose result type is the expression of a scalar field type, at an offset that is
  a multiple of its width and below `2 ^ 32` bytes; so they are a `HolderScalarReads` whose pairs,
  locals and indices are those of the object reads (`holderScalarReadsChecked_sound`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- `holderObjectReads lets`: the `let`s of `lets` that read an object field `let y := z.i`, in
order. -/
def holderObjectReads (lets : List (LetDecl .impure)) : List (LetDecl .impure) :=
  lets.filter fun declaration =>
    match declaration.value with
    | .oproj _ _ => true
    | _ => false

/-- A list of `let`s that reads no object field has no object reads: the empty list is one. -/
example : holderObjectReads [] = [] := rfl

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `holderScalarReadsChecked x masked lets`: each `let` of `lets` reads a field of `x` into a
local other than `x` and the locals of `masked` and of the object field reads before it: an object
field `let y := x.i` at an object type, which joins `masked`, or a scalar field
`let y := sproj[n, k] x` whose result type is the expression of a scalar field type `fieldType`
(`scalarFieldTypeOf?`), with `k` a multiple of the width of `fieldType` and `8 * n + k < 2 ^ 32`.
The locals are compared by the UTF-8 bytes of their names. -/
def holderScalarReadsChecked (x : FVarId) : List FVarId → List (LetDecl .impure) → Bool
  | _, [] => true
  | masked, declaration :: lets =>
      x != declaration.fvarId && masked.all (· != declaration.fvarId) &&
        match declaration.value with
        | .oproj _ objectId =>
            objectId == x && Direct.isObjectType declaration.type &&
              holderScalarReadsChecked x (declaration.fvarId :: masked) lets
        | .sproj wordIndex offset objectId =>
            objectId == x &&
              (match scalarFieldTypeOf? declaration.type with
                | some fieldType =>
                    offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
                      decide (8 * wordIndex + offset < UInt32.size)
                | none => false) &&
              holderScalarReadsChecked x masked lets
        | _ => false

/-- The `let`s that pass `holderReadsChecked` read object fields only: `holderObjectReads` keeps
them all, for every holder, locals and list of `let`s. -/
theorem holderObjectReads_of_holderReadsChecked {x : FVarId} :
    ∀ {masked : List FVarId} {lets : List (LetDecl .impure)},
      holderReadsChecked x masked lets = true → holderObjectReads lets = lets
  | _, [], _ => rfl
  | _, declaration :: lets, checked => by
      simp only [holderReadsChecked, Bool.and_eq_true] at checked
      obtain ⟨⟨⟨⟨read, _⟩, _⟩, _⟩, rest⟩ := checked
      have tail := holderObjectReads_of_holderReadsChecked rest
      unfold holderObjectReads at tail ⊢
      rw [List.filter_cons, tail]
      cases value : declaration.value with
      | oproj => simp
      | _ => simp [value] at read

/-- `holderScalarReadsChecked` is sound: `let`s that pass it from `masked` are a
`HolderScalarReads` of `x` from the pairs of the locals and positions of their object reads
(`holderObjectReads`) followed by `released`, from `masked` and `indices`, to `released`, the
locals of their object reads in reverse order before `masked`, and the positions of their object
reads in reverse order before `indices`, for every local, pairs, locals, indices and list of
`let`s. -/
theorem holderScalarReadsChecked_sound {x : FVarId} {released : List (FVarId × Nat)} :
    ∀ {masked : List FVarId} {indices : List Nat} {lets : List (LetDecl .impure)},
      holderScalarReadsChecked x masked lets = true →
        HolderScalarReads x lets
          ((holderObjectReads lets).map (fun declaration =>
              (declaration.fvarId, holderReadIndex declaration)) ++ released)
          masked indices released (((holderObjectReads lets).map (·.fvarId)).reverse ++ masked)
          (((holderObjectReads lets).map holderReadIndex).reverse ++ indices)
  | masked, indices, [], _ => by
      simp only [holderObjectReads, List.filter_nil, List.map_nil, List.nil_append,
        List.reverse_nil]
      exact .nil
  | masked, indices, declaration :: lets, checked => by
      have distinct : ∀ {left right : FVarId}, (left != right) = true → left.name ≠ right.name := by
        intro ⟨left⟩ ⟨right⟩ different same
        simp only at same
        subst same
        simp at different
      simp only [holderScalarReadsChecked, Bool.and_eq_true] at checked
      obtain ⟨⟨xFresh, maskedFresh⟩, rest⟩ := checked
      have fresh : x.name ≠ declaration.fvarId.name ∧
          ∀ other ∈ masked, other.name ≠ declaration.fvarId.name :=
        ⟨distinct xFresh, fun other member =>
          distinct (List.all_eq_true.mp maskedFresh other member)⟩
      cases value : declaration.value with
      | oproj index objectId =>
          simp only [value, Bool.and_eq_true, beq_iff_eq] at rest
          obtain ⟨⟨rfl, objectType⟩, tail⟩ := rest
          have objectRead :
              holderObjectReads (declaration :: lets) = declaration :: holderObjectReads lets := by
            simp [holderObjectReads, value]
          have indexEq : holderReadIndex declaration = index := by
            simp [holderReadIndex, value]
          have later := holderScalarReadsChecked_sound (released := released)
            (masked := declaration.fvarId :: masked)
            (indices := holderReadIndex declaration :: indices) tail
          rw [objectRead]
          simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
            List.nil_append]
          exact .read (by rw [indexEq]; exact value) objectType fresh later
      | sproj wordIndex offset objectId =>
          simp only [value, Bool.and_eq_true, beq_iff_eq] at rest
          obtain ⟨⟨rfl, layout⟩, tail⟩ := rest
          cases found : scalarFieldTypeOf? declaration.type with
          | none => simp [found] at layout
          | some fieldType =>
              simp only [found, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at layout
              obtain ⟨aligned, fit⟩ := layout
              have scalarRead :
                  holderObjectReads (declaration :: lets) = holderObjectReads lets := by
                simp [holderObjectReads, value]
              rw [scalarRead]
              exact .scalar value (scalarFieldTypeOf?_sound found) aligned fit fresh
                (holderScalarReadsChecked_sound tail)
      | _ => simp [value] at rest

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
