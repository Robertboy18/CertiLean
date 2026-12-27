/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Layout
public import CertiLean.Program.Ground.NameHash
public import CertiLean.Source.Claim.ArrayCall

import all CertiLean.Source.Extern

/-!
# `Name` literals: their ground values and their calls in the source model

The compiler emits a `Name` literal as calls of `Lean.Name.mkStr1` to `Lean.Name.mkStr8` on
string literals, or of `Lean.Name.str._override` and `Lean.Name.num._override` on a prefix and a
string or a small number. Each allocates a constructor object with the tag of `Name.str` (1) or
`Name.num` (2), the prefix and the component as its two object fields, and the computed field
`Name.hash` as its 8 scalar bytes; the anonymous name is the boxed `0`.

Ground side, evaluated by the kernel:

* `groundNameHash? v`: the hash that the ground value `v` of a name stores (`1723` for the boxed
  `0`, the word after the object fields of a constructor with tag 1 or 2).
* `nameStr? pre s`, `nameNum? pre v`, `nameStrs? pre ss`: the ground value of `Name.str pre s`,
  `Name.num pre v` and of the names `pre.s₁...sₖ`, with the hash `mixHash64` of the hash of the
  prefix and `stringHash s` or `numHash v` (`Program.Ground.NameHash`).
* `nameCall? f grounds`: the ground value of a call of `f` on the ground arguments `grounds`, when
  `f` is one of `nameOpNames`.

Source side, the model of these calls:

* `nameHashAt heap v`: the hash that the value `v` of a name stores in `heap`, read as
  `groundNameHash?` reads it.
* `NameCall f values state state' result`: a call of one of `nameOpNames` allocates the objects of
  its name, with the hash `mixHash64` of the stored hash of the prefix and `stringHash` of the
  string or `numHash` of the number (`NameStrStep`, `NameStrs`).
* `Primitives.withNameCalls p`: the primitives `p` with these calls added.
* `nameCall?_mem`, `NameCall.mem`, `not_nameCall_nil`: only the names of `nameOpNames` have a
  ground value or a call, and none of them has a call without argument.
* `nameOpNames_facts`: no name of `nameOpNames` is a modeled extern of `Source.primNames` or an
  `Array` call of the table.

That `NameCall` is what the compiled functions do is a modeling assumption. It says that the
runtime's `lean_string_hash` is `stringHash` and that the compiled `mixHash` is
`lean_uint64_mix_hash`, which the kernel cannot check. That the body of `lean_uint64_mix_hash` in
lean.h computes `mixHash64` is a theorem (`Contract.MixHash`).
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open Lean
open CertiLean.Runtime (Value HeapObject Heap Primitives)

/-- The 8 little-endian bytes of `hash`. -/
def hashBytes (hash : UInt64) : List UInt8 :=
  (List.range 8).map fun index => (hash >>> (8 * index).toUInt64).toUInt8

/-- The words after the object fields of a name object that stores `hash`. -/
def hashWords (hash : UInt64) : List Nat := wordsOfBytes ((hashBytes hash).map UInt8.toNat)

/-- The hash stored in the words `words` after the object fields of a name object: its only word. -/
def hashOfWords : List Nat → Option UInt64
  | [word] => some word.toUInt64
  | _ => none

/-- The hash stored by the ground value of a name: `1723` for the anonymous name (the boxed `0`),
the only word after the object fields of a constructor with the tag 1 or 2. -/
def groundNameHash? : GroundValue → Option UInt64
  | .boxed number => if number = 0 then some 1723 else none
  | .constructor tag _ words => if tag = 1 ∨ tag = 2 then hashOfWords words else none
  | _ => none

/-- The ground value of `Name.str pre text`. -/
def nameStr? (pre : GroundValue) (text : String) : Option GroundValue :=
  (groundNameHash? pre).map fun hash =>
    .constructor 1 [pre, .string text] (hashWords (mixHash64 hash (stringHash text)))

/-- The ground value of `Name.num pre number`. -/
def nameNum? (pre : GroundValue) (number : Nat) : Option GroundValue :=
  (groundNameHash? pre).map fun hash =>
    .constructor 2 [pre, .boxed number] (hashWords (mixHash64 hash (numHash number)))

/-- The ground value of the name `pre` followed by the string components `strings`. -/
def nameStrs? : GroundValue → List GroundValue → Option GroundValue
  | pre, [] => some pre
  | pre, .string text :: rest => (nameStr? pre text).bind fun name => nameStrs? name rest
  | _, _ => none

/-- The function that the compiler calls for `Name.str`. -/
def strOverride : Name := `Lean.Name.str._override

/-- The function that the compiler calls for `Name.num`. -/
def numOverride : Name := `Lean.Name.num._override

/-- `Lean.Name.mkStr1` to `Lean.Name.mkStr8`, at the index of their number of strings minus one. -/
def mkStrNames : List Name :=
  [``Lean.Name.mkStr1, ``Lean.Name.mkStr2, ``Lean.Name.mkStr3, ``Lean.Name.mkStr4,
    ``Lean.Name.mkStr5, ``Lean.Name.mkStr6, ``Lean.Name.mkStr7, ``Lean.Name.mkStr8]

/-- The functions that build a name: `strOverride`, `numOverride` and `mkStrNames`. -/
def nameOpNames : List Name := strOverride :: numOverride :: mkStrNames

section Bytes

attribute [local instance high] Utf8.Name.bytesDecEq

/-- The ground value of a call of `name` on the ground arguments `grounds`: `nameStr?` for
`strOverride` on a prefix and a string, `nameNum?` for `numOverride` on a prefix and a boxed
number, `nameStrs?` from the anonymous name for the function of `mkStrNames` that takes as many
strings as `grounds` has. The names are compared by their UTF-8 bytes (`Utf8.Name.bytesDecEq`). -/
def nameCall? (name : Name) (grounds : List GroundValue) : Option GroundValue :=
  if name = strOverride then
    match grounds with
    | [pre, .string text] => nameStr? pre text
    | _ => none
  else if name = numOverride then
    match grounds with
    | [pre, .boxed number] => nameNum? pre number
    | _ => none
  else if 0 < grounds.length ∧ mkStrNames[grounds.length - 1]? = some name then
    nameStrs? (.boxed 0) grounds
  else none

end Bytes

/-- The hash that the value `value` of a name stores in `heap`: `1723` for the boxed `0`, the word
after the object fields of a constructor object with the tag 1 or 2 (as `groundNameHash?`). -/
def nameHashAt (heap : Heap) : Value → Option UInt64
  | .tagged number => if number = 0 then some 1723 else none
  | .heap address =>
      match heap address with
      | some object =>
          match object.payload with
          | .constructor _ usizes bytes =>
              if object.header.tag = 1 ∨ object.header.tag = 2 then
                hashOfWords (usizes.map UInt64.toNat ++ wordsOfBytes (bytes.map UInt8.toNat))
              else none
          | _ => none
      | none => none
  | .scalar _ => none

/-- The object of a name with the tag `tag`, the object fields `fields` and the hash `hash`: the
single-threaded count one, `m_other` the number of fields, no `size_t` field and the 8 bytes of
the hash. -/
def nameObject (tag : Nat) (fields : List Value) (hash : UInt64) : HeapObject where
  header := { references := .singleThreaded 1, tag, other := fields.length }
  payload := .constructor fields [] (hashBytes hash)

/-- `Name.str pre str`: `str` is a string object of `text`, and the step allocates the name object
of tag 1 with the fields `pre` and `str` and the hash `mixHash64` of the hash of `pre` and
`stringHash text`. -/
def NameStrStep (pre str : Value) (state state' : CertiLean.Runtime.State) (result : Value) :
    Prop :=
  ∃ hash text address object, nameHashAt state.heap pre = some hash ∧ str = .heap address ∧
    state.heap address = some object ∧ object.payload = (HeapObject.initialString text).payload ∧
    (state', result) = state.allocate (nameObject 1 [pre, str] (mixHash64 hash (stringHash text)))

/-- `NameStrs pre strs state state' result`: the `Name.str` steps of the strings `strs` in order,
from the name `pre`. -/
inductive NameStrs :
    Value → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value → Prop where
  /-- No string: the name `pre`. -/
  | nil (pre : Value) (state : CertiLean.Runtime.State) : NameStrs pre [] state state pre
  /-- A `Name.str` step on the first string, then the others on its name. -/
  | cons {pre str value result : Value} {rest : List Value}
      {state middle state' : CertiLean.Runtime.State}
      (step : NameStrStep pre str state middle value)
      (next : NameStrs value rest middle state' result) :
      NameStrs pre (str :: rest) state state' result

/-- The calls of `nameOpNames`: `strOverride` on a prefix and a string is `NameStrStep`;
`numOverride` on a prefix and a boxed number allocates the name object of tag 2 with the hash
`mixHash64` of the hash of the prefix and `numHash` of the number; the function of `mkStrNames`
for `k` strings is `NameStrs` from the anonymous name on its `k` arguments. -/
def NameCall (name : Name) (values : List Value) (state state' : CertiLean.Runtime.State)
    (result : Value) : Prop :=
  (name = strOverride ∧ ∃ pre str, values = [pre, str] ∧ NameStrStep pre str state state' result) ∨
  (name = numOverride ∧ ∃ pre number hash, values = [pre, .tagged number] ∧
    nameHashAt state.heap pre = some hash ∧
    (state', result) =
      state.allocate (nameObject 2 [pre, .tagged number] (mixHash64 hash (numHash number)))) ∨
  (0 < values.length ∧ mkStrNames[values.length - 1]? = some name ∧
    NameStrs (.tagged 0) values state state' result)

/-- The primitives `p` with the calls of `nameOpNames` added to its calls (`NameCall`). -/
def _root_.CertiLean.Runtime.Primitives.withNameCalls (p : Primitives) : Primitives :=
  { p with call := fun f vs s s' r => p.call f vs s s' r ∨ NameCall f vs s s' r }

attribute [local instance high] Utf8.Name.bytesDecEq Utf8.Name.bytesBEq in
/-- No name of `nameOpNames` is a modeled extern or an `Array` call of the table, and
`strOverride` and `numOverride` are not in `mkStrNames`. -/
theorem nameOpNames_facts :
    (∀ f ∈ nameOpNames, f ∉ Source.primNames ∧
      f ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) ∧
      strOverride ∉ mkStrNames ∧ numOverride ∉ mkStrNames ∧ strOverride ≠ numOverride := by
  decide +kernel

/-- Only a name of `nameOpNames` has a ground value of a call. -/
theorem nameCall?_mem {name : Name} {grounds : List GroundValue} {ground : GroundValue}
    (found : nameCall? name grounds = some ground) : name ∈ nameOpNames := by
  unfold nameCall? at found
  split at found
  · rename_i same
    exact same ▸ List.mem_cons_self ..
  · split at found
    · rename_i _ same
      exact same ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · split at found
      · rename_i _ _ index
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_of_getElem? index.2))
      · cases found

/-- Only a name of `nameOpNames` has a call. -/
theorem NameCall.mem {name : Name} {values : List Value} {state state' : CertiLean.Runtime.State}
    {result : Value}
    (call : NameCall name values state state' result) : name ∈ nameOpNames := by
  rcases call with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, index, -⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? index))

/-- No call of `nameOpNames` has no argument. -/
theorem not_nameCall_nil {name : Name} {state state' : CertiLean.Runtime.State} {result : Value} :
    ¬ NameCall name [] state state' result := by
  rintro (⟨-, _, _, same, -⟩ | ⟨-, _, _, _, same, -⟩ | ⟨positive, -⟩)
  · cases same
  · cases same
  · cases positive

/-- At `Source.Model.prims` with the `Array` calls, no name of `nameOpNames` has a call. -/
theorem not_call_withArrayCalls_name {f : Name} (member : f ∈ nameOpNames) {vs : List Value}
    {s s' : CertiLean.Runtime.State} {r : Value} :
    ¬ Source.Model.prims.withArrayCalls.call f vs s s' r :=
  Source.Model.not_call_withArrayCalls_prims (nameOpNames_facts.1 f member).1
    (nameOpNames_facts.1 f member).2

end CertiLean.EmitC.ToClight
