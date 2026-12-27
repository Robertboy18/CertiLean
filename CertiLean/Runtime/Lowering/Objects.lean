/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Layout
public import CertiLean.Runtime.Lowering.Scalar

/-!
# The `lean.h` object structures as Clight composites

Lean 4.37's `lean.h` declares the object structures that the emitted C names: `lean_object`
(`lean.h:179-184`), `lean_ctor_object` (:218-221), `lean_array_object` (:224-229),
`lean_sarray_object` (:232-237), `lean_string_object` (:239-245), `lean_closure_object`
(:251-257), `lean_ref_object` (:259-262), `lean_thunk_object` (:264-268), `lean_task_imp`
(:274-284) and `lean_task_object` (:337-342). This module gives each of them as a Clight
composite definition (`composites`), with the members, member types and order of `lean.h`:

* a flexible array member `T m[]` is the member `m` of type `T[0]`, as CompCert 3.18's front end
  normalizes it;
* `_Atomic(T)` is `T`, as with the `stdatomic.h` that
  CompCert 3.18 needs for `lean.h`;
* `char` is signed (the x86-64 ABI), `size_t` is `unsigned long` (`ScalarClight.uint64Type`).

Composites are named by the typedef name (`lean_task_object` for `struct lean_task`) and members
by their C names, both through an identifier map `identifier : String → Clight.Ident`, which is
`LP64ClightContext.sourceIdentifier` in the LP64 context. The layout of the composites is what
CompCert's layout functions compute (`Concrete.buildCompositeEnvironment`): `compositeSize?` is
the size of a composite in that environment and `memberOffset?` the offset of a member.
`LP64ClightContext.objectCompositeSizes` and `LP64ClightContext.objectMemberOffsets` record them
for the LP64 identifiers.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight.Objects

open CertiLean.CompCert.V318

section Composites

variable (identifier : String → Clight.Ident)

/-- `struct T` for the composite named by the typedef name `name`. -/
def structType (name : String) : Clight.CType :=
  .struct (identifier name) Clight.noAttr

/-- `lean_object *`. -/
def objectPointerType : Clight.CType :=
  .pointer (structType identifier "lean_object") Clight.noAttr

/-- The flexible array member `T m[]`, of type `T[0]`. -/
def flexibleMember (name : String) (element : Clight.CType) : Clight.Member :=
  .plain (identifier name) (.array element 0 Clight.noAttr)

/-- The member `lean_object m_header`. -/
def headerMember : Clight.Member :=
  .plain (identifier "m_header") (structType identifier "lean_object")

/-- A struct composite named `name` with `members` and no attribute. -/
def structComposite (name : String) (members : List Clight.Member) :
    Clight.CompositeDefinition where
  name := identifier name
  kind := .struct
  members := members
  attr := Clight.noAttr

/-- `lean_object` (`lean.h:179-184`): `int m_rc` and the bit fields `m_cs_sz:16`, `m_other:8`, `m_tag:8`. -/
def objectComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_object" [
    .plain (identifier "m_rc") (.int .i32 .signed Clight.noAttr),
    .bitfield (identifier "m_cs_sz") .i32 .unsigned Clight.noAttr 16 false,
    .bitfield (identifier "m_other") .i32 .unsigned Clight.noAttr 8 false,
    .bitfield (identifier "m_tag") .i32 .unsigned Clight.noAttr 8 false]

/-- `lean_ctor_object` (`lean.h:218-221`): `m_header` and `lean_object * m_objs[]`. -/
def ctorComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_ctor_object" [
    headerMember identifier,
    flexibleMember identifier "m_objs" (objectPointerType identifier)]

/-- `lean_array_object` (`lean.h:224-229`): `m_header`, `m_size`, `m_capacity`, `m_data[]`. -/
def arrayComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_array_object" [
    headerMember identifier,
    .plain (identifier "m_size") ScalarClight.uint64Type,
    .plain (identifier "m_capacity") ScalarClight.uint64Type,
    flexibleMember identifier "m_data" (objectPointerType identifier)]

/-- `lean_sarray_object` (`lean.h:232-237`): `m_header`, `m_size`, `m_capacity`, `uint8_t m_data[]`. -/
def sarrayComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_sarray_object" [
    headerMember identifier,
    .plain (identifier "m_size") ScalarClight.uint64Type,
    .plain (identifier "m_capacity") ScalarClight.uint64Type,
    flexibleMember identifier "m_data" (.int .i8 .unsigned Clight.noAttr)]

/--
`lean_string_object` (`lean.h:239-245`): `m_header`, `m_size`, `m_capacity`, `m_length`,
`char m_data[]`.
-/
def stringComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_string_object" [
    headerMember identifier,
    .plain (identifier "m_size") ScalarClight.uint64Type,
    .plain (identifier "m_capacity") ScalarClight.uint64Type,
    .plain (identifier "m_length") ScalarClight.uint64Type,
    flexibleMember identifier "m_data" (.int .i8 .signed Clight.noAttr)]

/--
`lean_closure_object` (`lean.h:251-257`): `m_header`, `void * m_fun`, `uint16_t m_arity`,
`uint16_t m_num_fixed`, `lean_object * m_objs[]`.
-/
def closureComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_closure_object" [
    headerMember identifier,
    .plain (identifier "m_fun") (.pointer .void Clight.noAttr),
    .plain (identifier "m_arity") (.int .i16 .unsigned Clight.noAttr),
    .plain (identifier "m_num_fixed") (.int .i16 .unsigned Clight.noAttr),
    flexibleMember identifier "m_objs" (objectPointerType identifier)]

/-- `lean_ref_object` (`lean.h:259-262`): `m_header` and `lean_object * m_value`. -/
def refComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_ref_object" [
    headerMember identifier,
    .plain (identifier "m_value") (objectPointerType identifier)]

/-- `lean_thunk_object` (`lean.h:264-268`): `m_header`, `m_value`, `m_closure`. -/
def thunkComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_thunk_object" [
    headerMember identifier,
    .plain (identifier "m_value") (objectPointerType identifier),
    .plain (identifier "m_closure") (objectPointerType identifier)]

/--
`lean_task_imp` (`lean.h:274-284`): `m_closure`, the `struct lean_task *` members `m_head_dep`
and `m_next_dep`, `unsigned m_prio` and the `uint8_t` members `m_canceled`, `m_keep_alive`,
`m_deleted`.
-/
def taskImplementationComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_task_imp" [
    .plain (identifier "m_closure") (objectPointerType identifier),
    .plain (identifier "m_head_dep")
      (.pointer (structType identifier "lean_task_object") Clight.noAttr),
    .plain (identifier "m_next_dep")
      (.pointer (structType identifier "lean_task_object") Clight.noAttr),
    .plain (identifier "m_prio") (.int .i32 .unsigned Clight.noAttr),
    .plain (identifier "m_canceled") (.int .i8 .unsigned Clight.noAttr),
    .plain (identifier "m_keep_alive") (.int .i8 .unsigned Clight.noAttr),
    .plain (identifier "m_deleted") (.int .i8 .unsigned Clight.noAttr)]

/-- `lean_task_object` (`struct lean_task`, `lean.h:337-342`): `m_header`, `m_value`, `m_imp`. -/
def taskComposite : Clight.CompositeDefinition :=
  structComposite identifier "lean_task_object" [
    headerMember identifier,
    .plain (identifier "m_value") (objectPointerType identifier),
    .plain (identifier "m_imp")
      (.pointer (structType identifier "lean_task_imp") Clight.noAttr)]

/-- The object composites in dependency order: `lean_object` first. -/
def composites : List Clight.CompositeDefinition := [
  objectComposite identifier, ctorComposite identifier, arrayComposite identifier,
  sarrayComposite identifier, stringComposite identifier, closureComposite identifier,
  refComposite identifier, thunkComposite identifier, taskImplementationComposite identifier,
  taskComposite identifier]

/-- The typedef names of the composites, in the order of `composites`. -/
def typeNames : List String := [
  "lean_object", "lean_ctor_object", "lean_array_object", "lean_sarray_object",
  "lean_string_object", "lean_closure_object", "lean_ref_object", "lean_thunk_object",
  "lean_task_imp", "lean_task_object"]

/--
The checked layout environment of the object composites, `Concrete.buildCompositeEnvironment`
of `composites`, or `none` when CompCert's layout functions reject them.
-/
def environment? : Option Concrete.CompositeEnvironment :=
  match Concrete.buildCompositeEnvironment (composites identifier) with
  | .ok environment => some environment
  | .error _ => none

/-- `sizeof` of the composite `name` in the layout environment of the object composites. -/
def compositeSize? (name : Clight.Ident) : Option Int :=
  (environment? identifier).bind fun environment => (environment name).map (·.size)

/--
The byte offset of the member named `member` of the composite named `name` (both C names) in the
layout environment of the object composites (`Concrete.fieldOffset`, CompCert's `field_offset`).
-/
def memberOffset? (name member : String) : Option Int :=
  (environment? identifier).bind fun environment =>
    (environment (identifier name)).bind fun composite =>
      match Concrete.fieldOffset environment (identifier member) composite.members with
      | .ok (offset, _) => some offset
      | .error _ => none

/--
Every composite of the layout environment of the object composites has the name, kind, members
and attribute of one of `composites`.
-/
theorem environment?_lookup {environment : Concrete.CompositeEnvironment}
    {name : Clight.Ident} {composite : Concrete.Composite}
    (built : environment? identifier = some environment)
    (lookup : environment name = some composite) :
    ∃ definition ∈ composites identifier, definition.name = name ∧
      composite.kind = definition.kind ∧ composite.members = definition.members ∧
        composite.attr = definition.attr := by
  unfold environment? at built
  split at built
  · rename_i laidOut building
    cases built
    rcases Concrete.addCompositeDefinitions_lookup building lookup with empty | found
    · cases empty
    · exact found
  · cases built

/-- With an injective identifier map, `objectComposite` is the only composite of `composites` named
`lean_object`. -/
theorem eq_objectComposite_of_mem (injective : Function.Injective identifier)
    {definition : Clight.CompositeDefinition} (member : definition ∈ composites identifier)
    (name : definition.name = identifier "lean_object") :
    definition = objectComposite identifier := by
  simp only [composites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (injective name) (by decide)

/-- With an injective identifier map, `ctorComposite` is the only composite of `composites` named
`lean_ctor_object`. -/
theorem eq_ctorComposite_of_mem (injective : Function.Injective identifier)
    {definition : Clight.CompositeDefinition} (member : definition ∈ composites identifier)
    (name : definition.name = identifier "lean_ctor_object") :
    definition = ctorComposite identifier := by
  simp only [composites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (injective name) (by decide)

end Composites

end CertiLean.EmitC.ToClight.Objects
