/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.Values
import LeanCodegen.Simulation.Concrete.Heap.Boundary
import LeanCodegen.Simulation.Concrete.SelfTail.Bind

/-!
# The initial checker state

A declaration with the parameters `params` is called with the arguments of a heap image
(`ImageArguments`, `Simulation/Concrete/Heap/Boundary.lean`): `HeapImage.source` allocates object
`i` of the image at address `i` with count 1, and `bindParams` of the runtime model binds the
parameters to the source arguments. The checker starts from `paramState params` (`walkDecl`,
`Source/Ownership/Check.lean`): an owned reference parameter holds one token of its argument
(`paramTokens`), a borrowed one and a scalar none.

* `Holds.initial`: when the parameters have distinct names and the image shares no cell
  (`ImageUnshared`) among the object fields of its objects and the tokens `paramTokens`, `Holds`
  holds for `paramState params`, no frame and no reuse cells, with the bound state as the logical
  and the counted state.
* `Values.initial`: when every parameter whose type is not a reference type gets a boxed scalar,
  `Values` holds for `paramState params` in the bound state.
* `Tracks.initial` bundles both.

The facts about the source state of an image (`HeapImage.sourceFrom_next`,
`HeapImage.read_sourceFrom`, `HeapImage.sourceFrom_heapBelowNext`, `HeapImage.sourceFrom_isSome`,
`HeapImage.sourceFrom_heapOwnedCountExcept`, `HeapImage.source_references`) hold for every image.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF

/-- Allocating a heap image moves `next` past one address per object. -/
theorem HeapImage.sourceFrom_next :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State),
      (HeapImage.sourceFrom state image).next = state.next + image.length
  | [], _ => rfl
  | _ :: rest, state => by
      rw [HeapImage.sourceFrom, HeapImage.sourceFrom_next rest]
      show state.next + 1 + rest.length = state.next + (rest.length + 1)
      exact (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)

/-- Allocating a heap image keeps the local variables. -/
theorem HeapImage.read_sourceFrom :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State) (x : FVarId),
      (HeapImage.sourceFrom state image).read x = state.read x
  | [], _, _ => rfl
  | _ :: rest, _, x =>
      (HeapImage.read_sourceFrom rest _ x).trans
        (LeanCodegen.Runtime.State.read_allocateConstructor _ _ _ x)

/-- Allocating a heap image keeps every object below `next`. -/
theorem HeapImage.sourceFrom_heapBelowNext :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State), state.HeapBelowNext →
      (HeapImage.sourceFrom state image).HeapBelowNext
  | [], _, hbelow => hbelow
  | _ :: rest, state, hbelow =>
      HeapImage.sourceFrom_heapBelowNext rest _ (state.allocate_heapBelowNext _ hbelow)

/-- Allocating a heap image from a state with an object at every address below `next` gives a
state with an object at every address below its `next`. -/
theorem HeapImage.sourceFrom_isSome :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State),
      (∀ address, address < state.next → (state.heap address).isSome) →
      ∀ address, address < (HeapImage.sourceFrom state image).next →
        ((HeapImage.sourceFrom state image).heap address).isSome
  | [], _, hpresent => hpresent
  | object :: rest, state, hpresent =>
      HeapImage.sourceFrom_isSome rest _ fun address hlt => by
        by_cases haddress : address = state.next
        · subst haddress
          rw [LeanCodegen.Runtime.State.allocateConstructor_lookup]
          rfl
        · have hlt' : address < state.next + 1 := hlt
          have hold : address < state.next := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt') haddress
          rw [LeanCodegen.Runtime.State.allocateConstructor_heap_of_lt _ _ _ hold]
          exact hpresent address hold

/-- Allocating a heap image adds the object fields of its objects to the heap edges into every
address. -/
theorem HeapImage.sourceFrom_heapOwnedCountExcept :
    ∀ (image : HeapImage) (state : LeanCodegen.Runtime.State) (target : Nat),
      (HeapImage.sourceFrom state image).heapOwnedCountExcept [] target =
        state.heapOwnedCountExcept [] target +
          LeanCodegen.Runtime.ownedAddressCount target
            ((image.flatMap (·.objectFields)).map ImageValue.source)
  | [], _, _ => rfl
  | object :: rest, state, target => by
      rw [HeapImage.sourceFrom, HeapImage.sourceFrom_heapOwnedCountExcept rest,
        LeanCodegen.Runtime.State.allocateConstructor_heapOwnedCountExcept _ _ _
          (List.not_mem_nil (a := state.next)) target,
        List.flatMap_cons, List.map_append, LeanCodegen.Runtime.ownedAddressCount_append]
      omega

/-- Every object of the source state of a heap image has count 1. -/
theorem HeapImage.source_references (image : HeapImage) :
    ∀ address object, image.source.heap address = some object →
      object.header.references = .singleThreaded 1 :=
  HeapImage.sourceFrom_heap (P := fun object => object.header.references = .singleThreaded 1)
    (fun _ _ => rfl) image _ fun _ _ hlookup => by cases hlookup

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open LeanCodegen.Runtime
open LeanCodegen.CompCert.V318.Concrete.Runtime (HeapImage ImageValue ImageArguments)

variable {byteOrder : ByteOrder}

/-- The tokens that `paramState params` holds of the arguments `values`:
`(paramVar param).kind.tokens` copies of the argument of each parameter (one for an owned
reference parameter, none for a borrowed or a scalar one). -/
def paramTokens : List (Param .impure) → List ImageValue → List ImageValue
  | param :: params, value :: values =>
      List.replicate (paramVar param).kind.tokens value ++ paramTokens params values
  | _, _ => []

/-- `paramTokens` takes its values among the arguments. -/
theorem mem_of_mem_paramTokens :
    ∀ {params : List (Param .impure)} {values : List ImageValue} {value : ImageValue},
      value ∈ paramTokens params values → value ∈ values
  | [], _, _, hmem => by simp [paramTokens] at hmem
  | _ :: _, [], _, hmem => by simp [paramTokens] at hmem
  | param :: params, head :: values, value, hmem => by
      rcases List.mem_append.mp hmem with hhead | hrest
      · exact (List.eq_of_mem_replicate hhead) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_paramTokens hrest)

/-- When every parameter reads its argument, the tokens of the parameters in their order are the
source values of `paramTokens`. -/
theorem tokensOf_params {logical : Runtime.State} :
    ∀ {params : List (Param .impure)} {values : List ImageValue},
      params.length = values.length →
      (∀ param value, (param, value) ∈ params.zip values →
        logical.read param.fvarId = some value.source) →
      tokensOf logical (params.map fun param => (param.fvarId, paramVar param)) =
        (paramTokens params values).map ImageValue.source
  | [], [], _, _ => rfl
  | [], _ :: _, hlength, _ => by simp at hlength
  | _ :: _, [], hlength, _ => by simp at hlength
  | param :: params, value :: values, hlength, hread => by
      rw [List.map_cons, tokensOf_cons, paramTokens, List.map_append, List.map_replicate,
        tokensOf_params (by simpa using hlength)
          (fun other otherValue hmem => hread other otherValue (List.mem_cons_of_mem _ hmem))]
      simp [varTokens, hread param value List.mem_cons_self]

/-- The parameters bound by `bindParams` of the runtime model to the source values of `values`,
with distinct names, read their arguments, and there are as many parameters as arguments. -/
theorem read_of_bindParams {primitives : Primitives} {params : List (Param .impure)}
    {values : List ImageValue} {state logical : Runtime.State}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : bindParams (Runtime.model primitives) params (values.map ImageValue.source) state =
      some logical) :
    params.length = values.length ∧
      ∀ param value, (param, value) ∈ params.zip values →
        logical.read param.fvarId = some value.source := by
  refine ⟨(bindParams_length_eq_of_some hbind).trans (List.length_map _),
    fun param value hmem => ?_⟩
  have hzip : (param, value.source) ∈ params.zip (values.map ImageValue.source) := by
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(param, value), hmem, rfl⟩
  exact LeanCodegen.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnames hbind hzip

/-- The initial `Holds` of a declaration with the parameters `params`, called with the arguments
`inputs` of a heap image: when the parameters have distinct names, `bindParams` of the runtime
model binds them to the source arguments in the source state of the image, and the image shares no
cell (`ImageUnshared`) among the object fields of its objects and the tokens
`paramTokens params inputs.values` of `paramState params`, `Holds` holds for `paramState params`,
no frame and no reuse cells, with the bound state as the logical and the counted state. -/
theorem Holds.initial {primitives : Primitives} {params : List (Param .impure)}
    (inputs : ImageArguments) {logical : Runtime.State}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : LeanCodegen.bindParams (Runtime.model primitives) params inputs.sources
      inputs.image.source = some logical)
    (hunshared : ImageUnshared inputs.image (paramTokens params inputs.values)) :
    Holds (paramState params) [] [] logical logical := by
  obtain ⟨hlength, hread⟩ := read_of_bindParams hnames hbind
  obtain ⟨hheap, hnext⟩ := State.heap_next_of_bindParams hbind
  have hsourceNext : inputs.image.source.next = inputs.image.length := by
    rw [HeapImage.source, HeapImage.sourceFrom_next]
    exact Nat.zero_add _
  have htokens : (tokensOf logical (paramState params) ++ []).Perm
      ((paramTokens params inputs.values).map ImageValue.source) := by
    rw [List.append_nil, paramState, List.map_reverse, ← tokensOf_params hlength hread]
    exact tokensOf_reverse_perm logical _
  have hbelow : logical.HeapBelowNext := by
    intro address object hlookup
    rw [hheap] at hlookup
    rw [hnext]
    exact HeapImage.sourceFrom_heapBelowNext _ _ (fun _ _ h => by cases h) address object hlookup
  have hkeys : ((paramState params).map (·.1)).Nodup := by
    have hids : (params.map (·.fvarId)).Nodup :=
      List.Pairwise.of_map (S := fun a b : Lean.Name => a ≠ b) (fun x : FVarId => x.name)
        (fun _ _ hne heq => hne (heq ▸ rfl)) (by rw [List.map_map]; exact hnames)
    simp only [paramState, List.map_reverse, List.map_map]
    exact (List.reverse_perm _).nodup_iff.mpr hids
  refine Holds.of_entry ⟨Rel.refl logical, hbelow,
    fun address object references hlookup hreferences => ?_, fun address hmem => ?_⟩ hkeys
  · have hone : references = 1 := by
      have := HeapImage.source_references inputs.image address object (hheap ▸ hlookup)
      rw [this] at hreferences
      exact (Option.some.inj hreferences).symm
    have hlt : address < inputs.image.length := hsourceNext ▸ hnext ▸ hbelow address object hlookup
    have hedges : logical.heapOwnedCount address = LeanCodegen.Runtime.ownedAddressCount address
        ((inputs.image.flatMap (·.objectFields)).map ImageValue.source) := by
      have hcount := HeapImage.sourceFrom_heapOwnedCountExcept inputs.image State.empty address
      simp only [State.heapOwnedCountExcept, Heap.ownedCountUpToExcept_nil] at hcount
      simp only [State.heapOwnedCount, hheap, hnext]
      rw [← HeapImage.source] at hcount
      rw [hcount]
      exact Nat.zero_add _
    have hshared := hunshared address hlt
    rw [List.map_append, ownedAddressCount_append] at hshared
    rw [ownedAddressCount_perm htokens, hedges, ownedAddressCount_nil, hone]
    omega
  · obtain ⟨value, hvalue, hsource⟩ := List.mem_map.mp (htokens.mem_iff.mp hmem)
    have hwf := inputs.valuesWellFormed value (mem_of_mem_paramTokens hvalue)
    cases value with
    | tagged _ => cases hsource
    | ref index =>
        cases hsource
        rw [hheap]
        refine HeapImage.sourceFrom_isSome inputs.image State.empty
          (fun _ h => absurd h (Nat.not_lt_zero _)) address ?_
        rw [← HeapImage.source, hsourceNext]
        exact hwf

/-- The initial `Values` of a declaration with the parameters `params`, called with the arguments
`inputs` of a heap image: when the parameters have distinct names, `bindParams` of the runtime
model binds them to the source arguments in the source state of the image, and every parameter
whose type is not a reference type (`refType`) gets a boxed scalar, `Values` holds for
`paramState params` with the bound state as the logical and the counted state. -/
theorem Values.initial {primitives : Primitives} {params : List (Param .impure)}
    (inputs : ImageArguments) {logical : Runtime.State}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : LeanCodegen.bindParams (Runtime.model primitives) params inputs.sources
      inputs.image.source = some logical)
    (hscalar : ∀ param value, (param, value) ∈ params.zip inputs.values →
      refType param.type = none → ∃ payload, value = .tagged payload) :
    Values byteOrder (paramState params) logical logical := by
  obtain ⟨hlength, hread⟩ := read_of_bindParams hnames hbind
  intro entry hmem value hvalue
  rw [paramState, List.mem_map] at hmem
  obtain ⟨param, hparam, rfl⟩ := hmem
  obtain ⟨argument, hzip⟩ :=
    LeanCodegen.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq hlength
      (List.mem_reverse.mp hparam)
  have hsame : value = argument.source :=
    Option.some.inj (hvalue.symm.trans (hread param argument hzip))
  subst hsame
  refine ⟨fun hkind => ?_, fun origin index hfield => ?_, fun info hctor _ => ?_,
    fun origin slot hslot => ?_⟩
  · cases htype : refType param.type with
    | some definite =>
        rcases hkind with hkind | hkind <;>
          (simp only [paramVar, htype] at hkind; split at hkind <;> cases hkind)
    | none =>
        obtain ⟨payload, rfl⟩ := hscalar param argument hzip htype
        intro address hheap
        cases hheap
  · simp only [paramVar] at hfield
    split at hfield <;> cases hfield
  · simp only [paramVar] at hctor
    split at hctor <;> cases hctor
  · simp only [paramVar] at hslot
    split at hslot <;> cases hslot

/-- The initial `Tracks` of a declaration with the parameters `params`, called with the arguments
`inputs` of a heap image, under the premises of `Holds.initial` and `Values.initial`. -/
theorem Tracks.initial {primitives : Primitives} {params : List (Param .impure)}
    (inputs : ImageArguments) {logical : Runtime.State}
    (hnames : (params.map fun param => param.fvarId.name).Nodup)
    (hbind : LeanCodegen.bindParams (Runtime.model primitives) params inputs.sources
      inputs.image.source = some logical)
    (hunshared : ImageUnshared inputs.image (paramTokens params inputs.values))
    (hscalar : ∀ param value, (param, value) ∈ params.zip inputs.values →
      refType param.type = none → ∃ payload, value = .tagged payload) :
    Tracks byteOrder (paramState params) [] [] logical logical :=
  ⟨Holds.initial inputs hnames hbind hunshared, Values.initial inputs hnames hbind hscalar⟩

end LeanCodegen.Source.Ownership.Invariant
