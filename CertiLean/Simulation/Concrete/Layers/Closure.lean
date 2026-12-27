/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.Closure
public import CertiLean.Simulation.Concrete.Abi
public import CertiLean.Simulation.Concrete.Layers.Union

/-!
# Runtime layer for closure allocation

The external calls that a partial application emits (`Direct.emitPartialApplication`), with their
CompCert memory transitions:

* `lean_alloc_closure(fun, arity, num_fixed)` (`lean.h:985`) allocates one fresh closure block,
  `closureAllocationMemory`, under the assertions `arity > 0` and `num_fixed < arity`;
* `lean_closure_set(o, i, a)` (`lean.h:999`) stores `a` in `m_objs[i]`, under the assertions
  that `o` is a closure (`lean_to_closure`) and `i < num_fixed`.

Both are `static inline` in `lean.h`; this layer states them as external contracts of the names
the reconstructed header declares (`PartialApplicationHeaderClight`), like the constructor layer
for `lean_alloc_ctor` and `lean_ctor_set`.

* `Call`, `extend`: the rules and the extended interface, whose calls are those of
  `externalCall_externalUnion_left` and `externalCall_externalUnion_right`;
* `Includes`, `call_transported`, `includes_extend`, `Includes.lift`: inclusion in a generic
  runtime, `Runtime.Includes` at the closure rules, as in `Layers/Includes.lean` (under
  `Includes runtime`, `extend runtime = runtime` is `Runtime.Includes.externalUnion_eq`);
* `Includes.allocation`, `Includes.setter`: the two calls in every runtime that includes the
  layer.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The CompCert external function of the header declaration of `lean_alloc_closure`. -/
def allocationExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context PartialApplicationHeaderClight.allocationName
    (ToClight.externalSignature PartialApplicationHeaderClight.allocationParameters
      (RuntimeHeaderClight.objectPointerType context) Clight.defaultCallingConvention)

/-- The CompCert external function of the header declaration of `lean_closure_set`. -/
def setterExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context PartialApplicationHeaderClight.setterName
    (ToClight.externalSignature (RuntimeHeaderClight.objectSetParameters context)
      .void Clight.defaultCallingConvention)

/--
The closure calls: `allocation` is `lean_alloc_closure(function, arity, numFixed)` returning the
fresh block of `closureAllocationMemory`; `setter` is `lean_closure_set(block, index, argument)`
on a closure whose `m_num_fixed` is `numFixed > index`, storing `argument` at
`closureArgumentOffset index`. Neither emits an event.
-/
inductive Call (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | allocation
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {function : Value}
      {arity numFixed : Nat}
      (arityPositive : 0 < arity)
      (numFixedFit : numFixed < arity)
      (arityFit : arity < UInt32.size)
      (external_eq : external = allocationExternal LP64ClightContext.context)
      (arguments_eq :
        arguments =
          [function, constructorNaturalValue arity, constructorNaturalValue numFixed])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .pointer memory.nextBlock Offset.zero)
      (transition :
        closureAllocationMemory memory function arity numFixed = some finalMemory) :
      Call base external arguments memory trace result finalMemory
  | setter
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {block : Block}
      {index numFixed : Nat}
      {carrier : UInt32}
      {argument : Value}
      (indexFit : index < numFixed)
      (numFixedFit : numFixed < 2 ^ 16)
      (external_eq : external = setterExternal LP64ClightContext.context)
      (arguments_eq :
        arguments = [.pointer block Offset.zero, constructorNaturalValue index, argument])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .undefined)
      (headerRead : memory.load .int32 block 4 = some (.int carrier))
      (tagRead :
        Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag)
      (fixedCountRead :
        memory.load .int16Unsigned block 18 = some (halfwordValue numFixed))
      (store :
        memory.store .int64 block (closureArgumentOffset index) argument =
          some finalMemory) :
      Call base external arguments memory trace result finalMemory

/-- Extend a runtime interface with the closure calls. -/
def extend (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call base)

/--
Every closure rule, read at the trace type of `runtime`, is an external call of `runtime`.
-/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes ClosureRuntimeLayer.Call runtime

/--
A closure rule of one runtime is a closure rule of every runtime with the same trace type and
empty trace.
-/
theorem Call.transport
    {source target : Runtime.Interface}
    (trace_eq : target.Trace = source.Trace)
    (emptyTrace_eq : HEq target.emptyTrace source.emptyTrace)
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : target.Trace}
    {result : Value}
    (call : Call source external arguments memory (cast trace_eq trace) result finalMemory) :
    Call target external arguments memory trace result finalMemory := by
  cases call with
  | allocation arityPositive numFixedFit arityFit external_eq arguments_eq trace_eq'
      result_eq transition =>
      refine .allocation arityPositive numFixedFit arityFit external_eq arguments_eq ?_
        result_eq transition
      apply eq_of_heq
      exact ((cast_heq trace_eq trace).symm.trans (heq_of_eq trace_eq')).trans
        emptyTrace_eq.symm
  | setter indexFit numFixedFit external_eq arguments_eq trace_eq' result_eq headerRead
      tagRead fixedCountRead store =>
      refine .setter indexFit numFixedFit external_eq arguments_eq ?_ result_eq headerRead
        tagRead fixedCountRead store
      apply eq_of_heq
      exact ((cast_heq trace_eq trace).symm.trans (heq_of_eq trace_eq')).trans
        emptyTrace_eq.symm

/-- A closure rule read at `externalUnion runtime added` is one read at `runtime`. -/
theorem call_transported :
    Runtime.Transported ClosureRuntimeLayer.Call := by
  intro runtime added external arguments memory trace result finalMemory call
  exact Call.transport (source := externalUnion runtime added) (target := runtime) rfl HEq.rfl call

/-- The extended interface includes the closure rules. -/
theorem includes_extend (base : Runtime.Interface) :
    ClosureRuntimeLayer.Includes (ClosureRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the closure rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    ClosureRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/-- `lean_alloc_closure` executes in every runtime that includes the closure layer. -/
theorem Includes.allocation
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {memory finalMemory : Memory.State}
    {function : Value}
    {arity numFixed : Nat}
    (arityPositive : 0 < arity)
    (numFixedFit : numFixed < arity)
    (arityFit : arity < UInt32.size)
    (transition :
      closureAllocationMemory memory function arity numFixed = some finalMemory) :
    runtime.externalCall (allocationExternal LP64ClightContext.context)
      [function, constructorNaturalValue arity, constructorNaturalValue numFixed] memory
      runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory :=
  includes.call
    (.allocation arityPositive numFixedFit arityFit rfl rfl rfl rfl transition)

/-- `lean_closure_set` executes in every runtime that includes the closure layer. -/
theorem Includes.setter
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    {memory finalMemory : Memory.State}
    {block : Block}
    {index numFixed : Nat}
    {carrier : UInt32}
    {argument : Value}
    (indexFit : index < numFixed)
    (numFixedFit : numFixed < 2 ^ 16)
    (headerRead : memory.load .int32 block 4 = some (.int carrier))
    (tagRead :
      Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag)
    (fixedCountRead :
      memory.load .int16Unsigned block 18 = some (halfwordValue numFixed))
    (store :
      memory.store .int64 block (closureArgumentOffset index) argument =
        some finalMemory) :
    runtime.externalCall (setterExternal LP64ClightContext.context)
      [.pointer block Offset.zero, constructorNaturalValue index, argument] memory
      runtime.emptyTrace .undefined finalMemory :=
  includes.call
    (.setter indexFit numFixedFit rfl rfl rfl rfl headerRead tagRead fixedCountRead store)

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureRuntimeLayer
