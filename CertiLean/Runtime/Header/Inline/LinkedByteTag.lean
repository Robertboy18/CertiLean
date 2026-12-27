/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ImmediateDefinitions
public import CertiLean.Runtime.Header.Inline.Original.ByteTag

/-!
# Linking the byte caller to the original immediate-object header

This module connects `ByteTagCaller.original_steps` to a lowered function and an assembled program:

* `layout? ids fn`: reads the parameter, the two locals, the two temporaries and the start label
  of `fn` by the shape of its lists and body, and takes the callees `lean_box`, the wrapper
  `lean_obj_tag_nat` and `lean_dec` from `ids`; it does not check the body;
* `required context ids`: the seven definitions the caller reaches, the Clight1 `lean_box`, the
  wrapper and the five definitions of `OriginalImmediateHeader.definitions ids`;
* `HeaderNames context ids`: the facts on the target and the identifiers that the byte proof needs
  (a 64-bit target, the `lean_object` type of `context`, a release slice with the projection
  identifiers and the `lean_is_scalar` of the tag slice, and an object parameter distinct from the
  helper names and temporaries);
* `bindings_of_layout`: under `HeaderNames`, `LocalNames` of the recovered layout, distinct program
  names and membership of every entry of `required`, the premises `OriginalBindings` of
  `original_steps` hold.
-/

@[expose] public section

namespace CertiLean.EmitC.ByteTagCaller

open CertiLean.CompCert.V318 Concrete GeneratedMain

/-- Recover candidate names without assuming any particular emitter numbering. A certificate
must still identify the entire lowered function with `function layout`. -/
def layout? (ids : OriginalImmediateHeader.Identifiers) (fn : Clight.Function) : Option Layout :=
  match fn.parameters, fn.variables, fn.temporaries, fn.body with
  | [(parameter, _)], [(saved, _), (result, _)], [(tagTemp, _), (boxTemp, _)], .label start _ =>
    some {
      start, parameter, saved, result, boxTemporary := boxTemp, tagTemporary := tagTemp,
      box := ids.release.box.box, tag := ids.wrapper, dec := ids.release.dec,
      object := ids.tag.projection.objectComposite }
  | _, _, _, _ => none

/-- The declarations supplied by the base header and the lowered prototype, together with the
five additional private definitions. No run is part of this list. -/
def required (context : ToClight.Context) (ids : OriginalImmediateHeader.Identifiers) :
    List (Clight.Ident × Clight.GlobDef) :=
  (ids.release.box.box, .function (.internal (Clight1.InitializationHeader.boxFunction context
    ids.release.box))) :: (ids.wrapper, .function (.internal (OriginalImmediateHeader.wrapperFunction ids))) ::
    OriginalImmediateHeader.definitions ids

/-- Only local identifier separation and the fixed target/layout facts depend on the identifier
resolver. Program-specific facts are checked against the assembled definitions. -/
structure HeaderNames (context : ToClight.Context) (ids : OriginalImmediateHeader.Identifiers) : Prop where
  width : context.target.pointerBits = 64
  object : context.leanObjectType = .struct ids.tag.projection.objectComposite Clight.noAttr
  projection : ids.release.projection = ids.tag.projection
  scalar : ids.release.isScalar = ids.tag.isScalar
  localNames : ids.tag.projection.objectParameter ∉ [ids.tag.isScalarTemporary,
    ids.tag.pointerTagTemporary, ids.tag.unboxTemporary, ids.tag.isScalar, ids.tag.unbox,
    ids.tag.objectTag, ids.release.box.box, ids.release.projection.callTemporary]

/-- Bind the byte proof to the caller's actual names and a single program's definitions. -/
theorem bindings_of_layout {program : CheckedProgram} {context ids fn caller}
    (header : HeaderNames context ids) (layout : layout? ids fn = some caller)
    (locals : LocalNames caller) (unique : (program.input.definitions.map Prod.fst).Nodup)
    (present : ∀ entry ∈ required context ids, entry ∈ program.input.definitions) :
    OriginalBindings program context caller ids.tag ids.release.box ids.release
      ids.tag.projection.objectParameter ids.tag.projection.objectParameter ids.tagTemporary ids.boxTemporary := by
  unfold layout? at layout
  split at layout <;> cases layout
  have distinct := header.localNames
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  rcases distinct with ⟨scalarTemp, pointerTemp, unboxTemp, scalar, unbox, tag, box, callTemp⟩
  refine {
    width := header.width, objectType := header.object, names := unique, locals := locals,
    object := rfl, boxSymbol := rfl, releaseObject := by rw [header.projection],
    releaseScalar := header.scalar, parameterScalar := scalarTemp, parameterPtrTag := pointerTemp,
    parameterUnbox := unboxTemp, scalarUnshadowed := Ne.symm scalar, unboxUnshadowed := Ne.symm unbox,
    wrapperTag := Ne.symm tag, wrapperBox := Ne.symm box,
    decTemp := by simpa only [header.projection] using Ne.symm callTemp,
    decScalar := by simpa only [header.scalar, header.projection] using Ne.symm scalar,
    scalarMember := present _ ?_, unboxMember := present _ ?_, tagMember := present _ ?_,
    boxMember := present _ ?_, wrapper := present _ ?_, decrement := present _ ?_ }
  all_goals simp [required, OriginalImmediateHeader.definitions, OriginalImmediateHeader.wrapperFunction]

end CertiLean.EmitC.ByteTagCaller
