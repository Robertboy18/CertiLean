/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie
public import CertiLean.EmitC.NameBytes

/-!
# The variables in scope by an index, for the kernel

The checks of a body ask at every `let` whether its variable is new, and at every use whether the variable is in scope.
A scan of the list of these variables makes such a check quadratic in the length of a chain of `let`s.
`containsVariable` gives the answer of `List.contains` without a scan (`containsVariable_eq`, the equation that
`kernel_form` of `CertiLean.Base.KernelForm` takes):

* A variable with a larger number than all variables of the list is not in it. Lean numbers the variables of a body in
  its order (`LCNF.Internalize`), so this answers for every new variable but the parameters of a join point, which have
  smaller numbers than the join point.
* Any other variable is looked up in an index of the list.

A check that goes down a body puts each new variable in front of its list. The largest number and the index of the
longer list then take one step from those of the shorter list, which the kernel has evaluated before.
-/

@[expose] public section

namespace CertiLean.EmitC

open Lean

/-- The largest number (`FVarId.index`) of the variables of a list, and 0 for the empty list. It is written with
`Nat.add` and `Nat.sub`, which the kernel computes on literals. -/
noncomputable def largestIndex (variables : List FVarId) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ largest => Nat.add largest (Nat.sub (FVarId.index x) largest)) variables

/-- No variable of the list has a larger number than `largestIndex`. -/
theorem index_le_largestIndex {variables : List FVarId} {x : FVarId} (member : x ∈ variables) :
    FVarId.index x ≤ largestIndex variables := by
  induction variables with
  | nil => cases member
  | cons y variables later =>
    show FVarId.index x ≤ largestIndex variables + (FVarId.index y - largestIndex variables)
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · have := later member
      omega

/-- The variables of a list in the leaves of a tree by their numbers (`FVarId.index`). The index of the tail of a list
is a subterm of the index of the list, so the depth cannot follow the length. With 64 leaves a scope of a hundred
variables has one or two in a leaf, and one of 700 variables has eleven. The lookup is right at every depth. -/
noncomputable def variableIndex (variables : List FVarId) : KeyTrie FVarId Unit :=
  List.rec (motive := fun _ => KeyTrie FVarId Unit) (.empty 6)
    (fun x _ index => index.insert (FVarId.index x) (x, ())) variables

/-- The index is the tree of the list that `KeyTrie.ofList` builds. -/
theorem variableIndex_eq (variables : List FVarId) :
    variableIndex variables = .ofList FVarId.index 6 (variables.map (·, ())) := by
  induction variables with
  | nil => rfl
  | cons x _ same => exact congrArg (fun index => index.insert (FVarId.index x) (x, ())) same

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

/-- `List.contains` for variables, by their numbers: `false` for one with a larger number than `largestIndex`, and the
lookup in the index of the list for any other. -/
noncomputable def containsVariable (variables : List FVarId) (x : FVarId) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (((variableIndex variables).bucket (FVarId.index x)).lookup x).isSome
    (Nat.ble (FVarId.index x) (largestIndex variables))

/-- `containsVariable` is `List.contains`, with the comparison of variables that the checks of a body use. -/
theorem containsVariable_eq : containsVariable = @List.contains FVarId _ := by
  funext variables x
  have found : (((variableIndex variables).bucket (FVarId.index x)).lookup x).isSome = variables.contains x := by
    rw [variableIndex_eq, KeyTrie.lookup_bucket_ofList]
    induction variables with
    | nil => rfl
    | cons y variables same =>
      rw [List.map_cons, List.lookup_cons, List.contains_cons, ← same]
      cases x == y <;> rfl
  rw [containsVariable, found]
  cases small : Nat.ble (FVarId.index x) (largestIndex variables) with
  | true => rfl
  | false =>
    refine (Bool.eq_false_iff.mpr fun member => ?_).symm
    have below := Nat.ble_eq_true_of_le (index_le_largestIndex (List.contains_iff_mem.mp member))
    exact Bool.false_ne_true (small.symm.trans below)

end ByteComparisons

end CertiLean.EmitC
