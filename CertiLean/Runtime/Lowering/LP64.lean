/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.OnceCell
public import CertiLean.Runtime.Lowering.Ground
public import CertiLean.Runtime.Lowering.LP64Names

/-!
# Concrete LP64 Clight lowering context

This module packages the deterministic source and temporary identifier maps
used by complete generated-C checks on the pinned LP64 target. The named types
are the once cell and the `lean.h` object structures of `Runtime.Lowering.Objects`,
whose sizes are those of their CompCert layouts. The explicit
global-initializer callback covers the generated module-initialization flags,
the ground strings (`ToClight.groundInitializer?`) and the other ground static
objects and pointers to them (`ToClight.objectInitializer?`); unsupported named
types and other explicit initializer forms are rejected by checked lowering.
-/

@[expose] public section

namespace CertiLean.EmitC.LP64ClightContext

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The once-cell identifiers of the LP64 context: the source identifiers of the once-cell type, state and lock
names. -/
def onceCellIdentifiers : OnceCellClight.Identifiers where
  composite := sourceIdentifier OnceCellClight.typeName
  state := sourceIdentifier OnceCellClight.stateName
  lock := sourceIdentifier OnceCellClight.lockName

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

set_option backward.match.sparseCases false in
/-- The concrete LP64 Clight lowering context: `sourceIdentifier` and `freshIdentifier` as identifier maps, the once
cell and `lean.h` object structures as named types, LP64 sizes, and the generated global initializers. The names are
compared by their UTF-8 bytes (`Utf8.decEq`) and the matches are compiled to plain `casesOn` (no sparse case
auxiliaries). -/
def context : ToClight.Context where
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  identifier := fun name =>
    some (sourceIdentifier name)
  freshIdentifier := fun index =>
    some (freshIdentifier index)
  namedType := fun name =>
    if name == OnceCellClight.typeName then
      some (OnceCellClight.type onceCellIdentifiers)
    else if name == "lean_string_object" then
      some (.struct (sourceIdentifier "lean_string_object") Clight.noAttr)
    -- Clight types carry no `const`: `const lean_object` is the structure `lean_object`.
    else if name == "lean_object" || name == "const lean_object" then
      some (.struct (sourceIdentifier "lean_object") Clight.noAttr)
    else if ToClight.Objects.typeNames.contains name then
      some (.struct (sourceIdentifier name) Clight.noAttr)
    else
      none
  leanObjectType :=
    .struct (sourceIdentifier "lean_object") Clight.noAttr
  sizeOf := fun type =>
    match type with
    | .int .i8 _ _ => some 1
    | .int .i16 _ _ => some 2
    | .int .i32 _ _ => some 4
    | .int .ibool _ _ => some 1
    | .long _ _ => some 8
    | .float .f32 _ => some 4
    | .float .f64 _ => some 8
    | .pointer _ _ => some 8
    | .struct identifier _ =>
        if identifier == onceCellIdentifiers.composite then
          some 8
        else
          ToClight.Objects.compositeSize? sourceIdentifier identifier
    | _ => none
  globalInitializer := fun definition =>
    match OnceCellClight.lowerGlobalInitializer definition with
    | some initializers =>
        some initializers
    | none =>
        match definition.type with
        | .bool => some [.int8 0]
        | _ =>
            match ToClight.groundInitializer? definition with
            | some initializers => some initializers
            | none => ToClight.objectInitializer? sourceIdentifier definition

end ByteComparisons

/-- `context.globalInitializer` as the match it is written with, compiled the default way. `context` compiles its
matches to plain `casesOn`, so a proof that restates the initializer as this match rewrites with this equation
instead of `change`. -/
theorem globalInitializer_eq (definition : Surface.GlobalDefinition) :
    context.globalInitializer definition =
      match OnceCellClight.lowerGlobalInitializer definition with
      | some onceCellInitializers => some onceCellInitializers
      | none =>
          match definition.type with
          | .bool => some [.int8 0]
          | _ =>
              match ToClight.groundInitializer? definition with
              | some groundInitializers => some groundInitializers
              | none => ToClight.objectInitializer? sourceIdentifier definition := by
  simp only [context]
  cases OnceCellClight.lowerGlobalInitializer definition with
  | some onceCellInitializers => rfl
  | none =>
      cases definition.type <;> (try rfl) <;>
        cases ToClight.groundInitializer? definition <;> rfl

/--
The concrete source-name encoder resolves every string and never aliases two
different names.
-/
theorem sourceIdentifiersInjective :
    context.SourceIdentifiersInjective := by
  intro left right identifier leftResolved rightResolved
  injection leftResolved with leftIdentifier
  injection rightResolved with rightIdentifier
  exact sourceIdentifier_injective (leftIdentifier.trans rightIdentifier.symm)

/-- The concrete identifier map resolves the pinned once-cell atoms exactly. -/
@[simp]
theorem onceCellIdentifiers_eq :
    OnceCellClight.identifiers context =
      .ok onceCellIdentifiers := by
  rfl

/--
The concrete LP64 context supplies the exact generated identifier requested at
every temporary-allocation index.
-/
def freshIdentifierSupply :
    ToClight.FreshIdentifierSupply context where
  identifier := freshIdentifier
  identifierResolution := by
    intro index
    rfl
  identifierInjective := freshIdentifier_injective

/--
With the LP64 identifiers, CompCert's layout functions accept the object composites of
`Runtime.Lowering.Objects` and give them the sizes of `lean.h` on x86-64, in the order of
`ToClight.Objects.typeNames`: 8 (`lean_object`), 8 (`lean_ctor_object`), 24 (`lean_array_object`),
24 (`lean_sarray_object`), 32 (`lean_string_object`), 24 (`lean_closure_object`),
16 (`lean_ref_object`), 24 (`lean_thunk_object`), 32 (`lean_task_imp`) and 24 (`lean_task_object`).
-/
theorem objectCompositeSizes :
    ToClight.Objects.typeNames.map
        (fun name => ToClight.Objects.compositeSize? sourceIdentifier (sourceIdentifier name)) =
      [some 8, some 8, some 24, some 24, some 32, some 24, some 16, some 24, some 32, some 24] := by
  decide +kernel

/--
With the LP64 identifiers, the byte offsets that CompCert's `field_offset` gives the members of
the object composites of `Runtime.Lowering.Objects`: the header at 0, the flexible arrays at the end of
their structures, and in particular the closure members `m_fun`, `m_arity`, `m_num_fixed` and
`m_objs` at 8, 16, 18 and 24.
-/
theorem objectMemberOffsets :
    [("lean_object", "m_rc"), ("lean_ctor_object", "m_header"), ("lean_ctor_object", "m_objs"),
      ("lean_array_object", "m_size"), ("lean_array_object", "m_capacity"),
      ("lean_array_object", "m_data"), ("lean_sarray_object", "m_size"),
      ("lean_sarray_object", "m_capacity"), ("lean_sarray_object", "m_data"),
      ("lean_string_object", "m_size"), ("lean_string_object", "m_capacity"),
      ("lean_string_object", "m_length"), ("lean_string_object", "m_data"),
      ("lean_closure_object", "m_fun"), ("lean_closure_object", "m_arity"),
      ("lean_closure_object", "m_num_fixed"), ("lean_closure_object", "m_objs"),
      ("lean_ref_object", "m_value"), ("lean_thunk_object", "m_value"),
      ("lean_thunk_object", "m_closure"), ("lean_task_imp", "m_closure"),
      ("lean_task_imp", "m_head_dep"), ("lean_task_imp", "m_next_dep"),
      ("lean_task_imp", "m_prio"), ("lean_task_imp", "m_canceled"),
      ("lean_task_imp", "m_keep_alive"), ("lean_task_imp", "m_deleted"),
      ("lean_task_object", "m_value"), ("lean_task_object", "m_imp")].map
        (fun (name, member) => ToClight.Objects.memberOffset? sourceIdentifier name member) =
      [some 0, some 0, some 8, some 8, some 16, some 24, some 8, some 16, some 24, some 8, some 16,
        some 24, some 32, some 8, some 16, some 18, some 24, some 8, some 8, some 16, some 0,
        some 8, some 16, some 24, some 28, some 29, some 30, some 8, some 16] := by
  decide +kernel

end CertiLean.EmitC.LP64ClightContext
