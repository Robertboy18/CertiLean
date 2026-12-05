/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.ClosureApply
import LeanCodegen.Simulation.Concrete.Layers.RefCount

/-!
# Runtime layer for the saturating cases of `lean_apply_1`

`lean_apply_1(f, a)` calls back into the program: in its exclusive saturating case with the direct
calling convention (`ApplyOneExclusiveCall`, arity at most `closureMaxArgs`) it calls the closure's
function `m_fun` on the fixed arguments followed by `a`, then frees the closure block
(`ApplyOneExclusiveRelease`) and returns what the callee returned. A CompCert external call is one
atomic transition, so this layer states the call as an external-call rule over a base runtime
`base` whose callee run is a run of the program itself in `clightModel program base`: the
exclusive rule of `extend program base` for `lean_apply_1` holds when

* the closure block gives the callee `m_fun` and its arguments (`ApplyOneExclusiveCall`);
* the callee is an internal function of `program`, of the function type through which
  `lean_apply_1` calls it (`calleeFunctionType`: `fixedCount + 1` object pointers to an object
  pointer);
* the callee runs in `clightModel program base` from its calling state on those arguments, under
  the stop continuation, to a returning state, emitting only empty traces;
* the closure block is then freed (`ApplyOneExclusiveRelease`).

The shared saturating case (a count other than 1 at byte 0 of the closure block, the
`lean_is_exclusive` test of `lean_apply_1`) keeps the closure: `lean_apply_1` increments each fixed
argument (`lean_inc`: a tagged scalar is skipped, an object's count changes as
`RefCountRuntimeLayer.IncrementMemory` by one, `FixedIncrements`), calls `m_fun` on the fixed
arguments followed by `a` in the memory after the increments, then runs `lean_dec_ref` on the
closure (`DecRefRuntimeLayer.Release`, which reads the count again after the call).

The external call returns the callee's result with the empty trace. The layer is stratified: a
callee that itself applies a closure needs `base` to contain this layer over a lower base. Partial
applications (`arity > fixedCount + 1`) and the array convention above `closureMaxArgs` have no
rule.

* `applyOneArity`, `applyOneExternal`: the header declaration of
  `lean_apply_1` and its CompCert external function;
* `calleeFunctionType`: the function type of the callee;
* `FixedIncrements`: the increments of the fixed arguments in the shared case;
* `Call`, `extend`, `call_external`: the rules and the extended interface;
* `exclusive_external`: the external call of `lean_apply_1` in `extend program base` from the four
  halves above.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- The fixed arity one of `lean_apply_1`. -/
def applyOneArity : ClosureApplicationHeaderClight.FixedArity where
  value := 1
  positive := by decide
  bounded := by decide

/-- The CompCert external function of the header declaration of `lean_apply_1`. -/
def applyOneExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  ToClight.externalFunction context
    (ClosureApplicationHeaderClight.fixedSpec context applyOneArity).name
    (ToClight.externalSignature
      (ClosureApplicationHeaderClight.fixedSpec context applyOneArity).arguments
      (ClosureApplicationHeaderClight.fixedSpec context applyOneArity).result
      Clight.defaultCallingConvention)

/--
The Clight function type through which `lean_apply_1` calls the function of a closure of arity
`arity`: `arity` object pointers to an object pointer, with the default calling convention.
-/
def calleeFunctionType (arity : Nat) : Clight.CType :=
  .function
    (List.replicate arity (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    Clight.defaultCallingConvention

/--
`lean_inc` on each of the fixed arguments `fixed` of a shared closure, in order, from `memory` to
`finalMemory`: a tagged scalar word (odd) is skipped, and the count of an object at `block`
changes as `RefCountRuntimeLayer.IncrementMemory memory block 1` (the rules `taggedInc` and
`heapInc` of `lean_inc` in `RefCountRuntimeLayer.Call`).
-/
inductive FixedIncrements : Memory.State → List Value → Memory.State → Prop
  | nil {memory : Memory.State} : FixedIncrements memory [] memory
  | scalar {memory finalMemory : Memory.State} {word : UInt64} {rest : List Value}
      (odd : word % 2 = 1) (tail : FixedIncrements memory rest finalMemory) :
      FixedIncrements memory (.long word :: rest) finalMemory
  | object {memory middle finalMemory : Memory.State} {block : Block} {rest : List Value}
      (increment : RefCountRuntimeLayer.IncrementMemory memory block 1 middle)
      (tail : FixedIncrements middle rest finalMemory) :
      FixedIncrements memory (.pointer block Offset.zero :: rest) finalMemory

/--
The rules of `lean_apply_1(closure, argument)` in the saturating cases with the direct calling
convention, over the base runtime `base` of the program `program`:

* `exclusive`: the closure block gives the callee `callee` and its arguments `calleeArguments`
  (`ApplyOneExclusiveCall`, of arity `fixedCount + 1 ≤ closureMaxArgs`); `callee` points to an
  internal function `function` of `program` of type `calleeFunctionType (fixedCount + 1)`;
  `function` runs in `clightModel program base` from its calling state on `calleeArguments` under
  the stop continuation in `memory` to the returning state with `result` in `returnMemory`, with
  only empty traces; and the free of the closure block takes `returnMemory` to `finalMemory`
  (`ApplyOneExclusiveRelease`);
* `shared`: the closure is the object at `block`, whose count `count` is not 1, of arity
  `fixedCount + 1 ≤ closureMaxArgs` with `fixedCount` fixed arguments `fixed`
  (`closureArgumentLoads`) and the function pointer `callee`; the increments of `fixed` take
  `memory` to `callMemory` (`FixedIncrements`); `function` runs as above on `fixed ++ [argument]`
  from `callMemory` to `result` in `returnMemory`; and `lean_dec_ref` on the closure takes
  `returnMemory` to `finalMemory` (`DecRefRuntimeLayer.Release`).

Both calls return `result` with the empty trace.
-/
inductive Call (program : CheckedProgram) (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | exclusive
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory returnMemory finalMemory : Memory.State}
      {trace : base.Trace}
      {result closure argument callee : Value}
      {calleeArguments : List Value}
      {fixedCount : Nat}
      {function : Clight.Function}
      {calleeTraces : List (clightModel program base).Trace}
      (external_eq : external = applyOneExternal LP64ClightContext.context)
      (arguments_eq : arguments = [closure, argument])
      (call : ApplyOneExclusiveCall memory closure argument callee calleeArguments fixedCount)
      (calleeLookup :
        (clightModel program base).findFunction callee = some (.internal function))
      (calleeType : ClightSemantics.functionType function = calleeFunctionType (fixedCount + 1))
      (run :
        ClightSemantics.Steps (clightModel program base)
          (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
          (.calling (.internal function) calleeArguments .stop memory) calleeTraces
          (.returning result .stop returnMemory))
      (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace)
      (trace_eq : trace = base.emptyTrace)
      (release : ApplyOneExclusiveRelease closure returnMemory finalMemory) :
      Call program base external arguments memory trace result finalMemory
  | shared
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory callMemory returnMemory finalMemory : Memory.State}
      {trace : base.Trace}
      {result argument callee : Value}
      {block : Block}
      {count : UInt32}
      {fixed : List Value}
      {fixedCount : Nat}
      {function : Clight.Function}
      {calleeTraces : List (clightModel program base).Trace}
      (external_eq : external = applyOneExternal LP64ClightContext.context)
      (arguments_eq : arguments = [.pointer block Offset.zero, argument])
      (direct : fixedCount + 1 ≤ RuntimeHeaderClight.closureMaxArgs)
      (countRead : memory.load .int32 block 0 = some (.int count))
      (notExclusive : count ≠ 1)
      (arityRead :
        memory.load .int16Unsigned block 16 = some (halfwordValue (fixedCount + 1)))
      (fixedCountRead : memory.load .int16Unsigned block 18 = some (halfwordValue fixedCount))
      (calleeRead : memory.load .int64 block 8 = some callee)
      (loads : closureArgumentLoads memory block 0 fixedCount = some fixed)
      (increments : FixedIncrements memory fixed callMemory)
      (calleeLookup :
        (clightModel program base).findFunction callee = some (.internal function))
      (calleeType : ClightSemantics.functionType function = calleeFunctionType (fixedCount + 1))
      (run :
        ClightSemantics.Steps (clightModel program base)
          (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
          (.calling (.internal function) (fixed ++ [argument]) .stop callMemory) calleeTraces
          (.returning result .stop returnMemory))
      (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace)
      (trace_eq : trace = base.emptyTrace)
      (release : DecRefRuntimeLayer.Release returnMemory block finalMemory) :
      Call program base external arguments memory trace result finalMemory

/-- Extend a runtime interface with the rules of `lean_apply_1` over it. -/
def extend (program : CheckedProgram) (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (Call program base)

/-- Every rule of the layer is a call of the extended interface. -/
theorem call_external
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call : Call program base external arguments memory trace result finalMemory) :
    (extend program base).externalCall external arguments memory trace result finalMemory :=
  Or.inr call

/--
`lean_apply_1(closure, argument)` executes in `extend program base` with the empty trace, returning
`result` in `finalMemory`, when the closure block gives the callee and its arguments
(`ApplyOneExclusiveCall`), the callee is an internal function of type
`calleeFunctionType (fixedCount + 1)` that runs silently in `clightModel program base` from its
calling state to `result` in `returnMemory`, and the free of the closure block takes
`returnMemory` to `finalMemory`.
-/
theorem exclusive_external
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {memory returnMemory finalMemory : Memory.State}
    {result closure argument callee : Value}
    {calleeArguments : List Value}
    {fixedCount : Nat}
    {function : Clight.Function}
    {calleeTraces : List (clightModel program base).Trace}
    (call : ApplyOneExclusiveCall memory closure argument callee calleeArguments fixedCount)
    (calleeLookup :
      (clightModel program base).findFunction callee = some (.internal function))
    (calleeType : ClightSemantics.functionType function = calleeFunctionType (fixedCount + 1))
    (run :
      ClightSemantics.Steps (clightModel program base)
        (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
        (.calling (.internal function) calleeArguments .stop memory) calleeTraces
        (.returning result .stop returnMemory))
    (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace)
    (release : ApplyOneExclusiveRelease closure returnMemory finalMemory) :
    (extend program base).externalCall (applyOneExternal LP64ClightContext.context)
      [closure, argument] memory base.emptyTrace result finalMemory :=
  call_external (.exclusive rfl rfl call calleeLookup calleeType run silent rfl release)

end LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
