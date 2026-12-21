/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.Definition
import CertiLean.Runtime.Header.Inline.UInt

/-!
# The Clight body of `lean_obj_tag_nat`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header function `lean_obj_tag_nat`
(lean.h:768), the extern of `getObjTagNat` (Init/Prelude.lean), which the code that Lean 4.37
emits for `T.ctorIdx` (`@[implemented_by T.ctorIdx._impl]`) calls on a type `T` with more than one
constructor:

    static inline lean_object* lean_obj_tag_nat(b_lean_obj_arg o) {
        return lean_box(lean_obj_tag(o));
    }

This module holds definitions only; `Simulation.Concrete.Cases.ObjTagNat` states their executions.

* `objectTagNat`: the body in the Clight1 form, which reads the parameter `o` from memory
  (`.variable`), as `SimplExpr` writes it: the call of `lean_obj_tag` (`unsigned (lean_object *)`)
  on `o` into the temporary `_t'1` (`tagTemporary`), then the call of `lean_box`
  (`lean_object *(size_t)`) on `_t'1` into `_t'2` (`boxTemporary`), then the return of `_t'2`. The
  argument `_t'1` of `lean_box` is not cast: its conversion from `unsigned` to `size_t` is the
  conversion of the call's argument to the parameter type. The temporaries are listed newest first,
  as in `fn_temps` of clightgen's output for the `lean.h` excerpt of `lean_obj_tag`.
* `names`, `objectTagNatFunction` and `definition`: the C names of the body, the body over a naming
  of them, and the table entry that the header-model check compares with clightgen's
  output for lean.h.
-/

namespace CertiLean.EmitC.ObjectTagNatClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The type `unsigned (lean_object *)` of `lean_obj_tag` over the structure tag `object`. -/
def objectTagType (object : Clight.Ident) : Clight.CType :=
  .function [UIntHeaderClight.objectPointer object] ScalarClight.uint32Type
    Clight.defaultCallingConvention

/-- The type `lean_object *(size_t)` of `lean_box` over the structure tag `object` (`size_t` is
`unsigned long` on the LP64 targets, `ScalarClight.uint64Type`). -/
def boxType (object : Clight.Ident) : Clight.CType :=
  .function [ScalarClight.uint64Type] (UIntHeaderClight.objectPointer object)
    Clight.defaultCallingConvention

/-- `lean_obj_tag_nat` (`lean.h:768`) on the parameter `parameter` of type `lean_object *`, in the
Clight1 form: the call of `objectTag` (`lean_obj_tag`) on the parameter into `tagTemporary`, the
call of `box` (`lean_box`) on `tagTemporary` into `boxTemporary`, and the return of `boxTemporary`;
`object` is the structure tag `lean_object`. -/
def objectTagNat (parameter tagTemporary boxTemporary objectTag box object : Clight.Ident) :
    Clight.Function where
  returnType := UIntHeaderClight.objectPointer object
  callingConvention := Clight.defaultCallingConvention
  parameters := [(parameter, UIntHeaderClight.objectPointer object)]
  variables := []
  temporaries :=
    [(boxTemporary, UIntHeaderClight.objectPointer object), (tagTemporary, ScalarClight.uint32Type)]
  body :=
    .sequence
      (.sequence
        (.call (some tagTemporary) (.variable objectTag (objectTagType object))
          [.variable parameter (UIntHeaderClight.objectPointer object)])
        (.call (some boxTemporary) (.variable box (boxType object))
          [.tempVariable tagTemporary ScalarClight.uint32Type]))
      (.return (some (.tempVariable boxTemporary (UIntHeaderClight.objectPointer object))))

/-- The C name of the temporary `_t'1` of `lean_obj_tag_nat`, which holds the tag. -/
def tagTemporaryName : String := "lean_header_temporary_tag"

/-- The C name of the temporary `_t'2` of `lean_obj_tag_nat`, which holds the boxed tag. -/
def boxTemporaryName : String := "lean_header_temporary_box"

/-- The C names of `lean_obj_tag_nat`: its parameter `o`, its temporaries, the functions
`lean_obj_tag` and `lean_box` it calls and the structure `lean_object` of its types. -/
def names : List String :=
  ["o", tagTemporaryName, boxTemporaryName, "lean_obj_tag", "lean_box", "lean_object"]

/-- The body `objectTagNat` over the naming `ident` of `names`. -/
def objectTagNatFunction (ident : String → Clight.Ident) : Clight.Function :=
  objectTagNat (ident "o") (ident tagTemporaryName) (ident boxTemporaryName) (ident "lean_obj_tag")
    (ident "lean_box") (ident "lean_object")

/-- `lean_obj_tag_nat` with the body `objectTagNat` over the names `names`. -/
def definition : UIntHeaderClight.Definition :=
  ⟨Surface.HeaderFunction.objectTagNat.symbol, names, objectTagNatFunction⟩

end CertiLean.EmitC.ObjectTagNatClight

namespace CertiLean.EmitC.Surface.HeaderFunction

/-- The Clight definition of each modeled `lean.h` function: `ObjectTagNatClight.definition` for
`objectTagNat`. -/
def definition : HeaderFunction → UIntHeaderClight.Definition
  | .objectTagNat => ObjectTagNatClight.definition

end CertiLean.EmitC.Surface.HeaderFunction
