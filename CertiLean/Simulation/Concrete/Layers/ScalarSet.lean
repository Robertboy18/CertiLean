/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Layers

/-!
# Operational runtime layer for constructor scalar setters

Under `-DLEAN_COMPCERT` the Lean 4.35.0 header declares the constructor
scalar setters without bodies, so in the concrete CompCert 3.18 model each
call is an `EF_external` transition.  This layer gives the three families
their memory effects, read off `lean.h` 4.35.0:

* `lean_ctor_set_<scalar>(o, offset, v)` stores `v` at
  `(uint8_t *)lean_ctor_obj_cptr(o) + offset`, that is at byte
  `8 + offset` of the object block.  The generated C already passes
  `sizeof(void *) * n + k` as `offset`, so the rule takes the C argument as it
  is (`scalar`);
* `lean_ctor_set_usize(o, i, v)` stores the `size_t` `v` at
  `lean_ctor_obj_cptr(o) + i`, byte `8 + 8 * i` (`usize`);
* `lean_ctor_set_tag(o, t)` assigns the 8-bit `m_tag` field, bits 24 to 31 of
  the `int` carrier at byte 4 (`setTag`).

All three return `void`, have no trace, and change memory only through one
CompCert `Memory.assign` at the stated location.  The layer extends any base
interface by disjunction, as the constructor layer does.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence

/-- The external payload of `lean_ctor_set_<type>`, as `externalSpecs` declares it. -/
def scalarExternal (context : ToClight.Context) (type : ScalarFieldType) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context type.update
    (ToClight.externalSignature
      [RuntimeHeaderClight.objectPointerType context,
        RuntimeHeaderClight.uint32Type, ScalarSetHeaderClight.clightValueType type]
      .void Clight.defaultCallingConvention)

/-- The external payload of `lean_ctor_set_usize`, as `externalSpecs` declares it. -/
def usizeExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_ctor_set_usize"
    (ToClight.externalSignature
      [RuntimeHeaderClight.objectPointerType context,
        RuntimeHeaderClight.uint32Type,
        InitializationHeaderClight.sizeType context]
      .void Clight.defaultCallingConvention)

/-- The external payload of `lean_ctor_set_tag`, as `externalSpecs` declares it. -/
def setTagExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_ctor_set_tag"
    (ToClight.externalSignature
      [RuntimeHeaderClight.objectPointerType context,
        RuntimeHeaderClight.uint8Type]
      .void Clight.defaultCallingConvention)

/--
Byte offset of a scalar setter's store: the C `offset` argument is relative
to `lean_ctor_obj_cptr`, which is 8 bytes into the object.
-/
def scalarOffset (offset : Nat) : Offset :=
  Offset.ofInt (Int.ofNat (8 + offset))

/-- Concrete scalar-setter calls contributed by this runtime layer. -/
inductive Call
    (base : Runtime.Interface)
    (program : CheckedProgram) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | scalar
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {block : Block}
      {offset : Nat}
      {value : Value}
      (type : ScalarFieldType)
      (offsetFit : offset < UInt32.size)
      (external_eq : external = scalarExternal LP64ClightContext.context type)
      (arguments_eq :
        arguments =
          [.pointer block Offset.zero, constructorNaturalValue offset, value])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .undefined)
      (assignment :
        Memory.assign program.composites (ScalarSetHeaderClight.clightValueType type) memory block
          (scalarOffset offset) .full value finalMemory) :
      Call base program external arguments memory trace result finalMemory
  | usize
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {block : Block}
      {index : Nat}
      {value : Value}
      (indexFit : index < UInt32.size)
      (external_eq : external = usizeExternal LP64ClightContext.context)
      (arguments_eq :
        arguments =
          [.pointer block Offset.zero, constructorNaturalValue index, value])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .undefined)
      (assignment :
        Memory.assign program.composites
          (InitializationHeaderClight.sizeType LP64ClightContext.context)
          memory block (Layout.constructorObjectFieldOffset index) .full value
          finalMemory) :
      Call base program external arguments memory trace result finalMemory
  | setTag
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {block : Block}
      {tag : UInt32}
      (tagFit : tag.toNat < 256)
      (external_eq : external = setTagExternal LP64ClightContext.context)
      (arguments_eq : arguments = [.pointer block Offset.zero, .int tag])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .undefined)
      (assignment :
        Memory.assign program.composites ProjectionHeaderClight.signedIntType
          memory block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
          (.int tag) finalMemory) :
      Call base program external arguments memory trace result finalMemory

/-- Extend a runtime interface with the scalar setters. -/
def extend (base : Runtime.Interface) (program : CheckedProgram) :
    Runtime.Interface where
  Trace := base.Trace
  emptyTrace := base.emptyTrace
  externalCall :=
    fun external arguments memory trace result finalMemory =>
      base.externalCall external arguments memory trace result finalMemory ∨
        Call base program external arguments memory trace result finalMemory

/--
Every scalar-setter rule, read at the trace type of `runtime`, is an external
call of `runtime`.
-/
def Includes (runtime : Runtime.Interface) (program : CheckedProgram) : Prop :=
  Runtime.Includes (ScalarSetRuntimeLayer.Call · program) runtime

/-- A scalar-setter rule read at `externalUnion runtime added` is one read at `runtime`. -/
theorem call_transported (program : CheckedProgram) :
    Runtime.Transported (ScalarSetRuntimeLayer.Call · program) := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | scalar type offsetFit external_eq arguments_eq trace_eq result_eq
      assignment =>
      exact
        .scalar type offsetFit external_eq arguments_eq trace_eq result_eq
          assignment
  | usize indexFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .usize indexFit external_eq arguments_eq trace_eq result_eq assignment
  | setTag tagFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .setTag tagFit external_eq arguments_eq trace_eq result_eq assignment

/-- The extended interface includes the scalar-setter rules. -/
theorem includes_extend (base : Runtime.Interface) (program : CheckedProgram) :
    ScalarSetRuntimeLayer.Includes (ScalarSetRuntimeLayer.extend base program) program :=
  includes_externalUnion (call_transported program) base

/-- Adding further rules to a runtime keeps the scalar-setter rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    ScalarSetRuntimeLayer.Includes (externalUnion runtime added) program :=
  Runtime.Includes.lift (call_transported program) includes added

/--
Extending a runtime that already includes the scalar-setter rules gives back
the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    (includes : ScalarSetRuntimeLayer.Includes runtime program) :
    ScalarSetRuntimeLayer.extend runtime program = runtime :=
  Runtime.Includes.externalUnion_eq (rules := (ScalarSetRuntimeLayer.Call · program)) includes

end CertiLean.CompCert.V318.Concrete.Runtime.ScalarSetRuntimeLayer
