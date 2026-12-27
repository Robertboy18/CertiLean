/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.ClosureApply
public import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# Runtime layer for the saturating cases of `lean_apply_n`

`lean_apply_n(f, a_1, …, a_n)`, for every fixed arity `n` of the header (`FixedArity`, `1 ≤ n ≤
closureMaxArgs`), calls back into the program: in its exclusive saturating case with the direct
calling convention (`ApplyExclusiveCall`, arity at most `closureMaxArgs`) it reads the closure's
function `m_fun` and its fixed arguments, frees the closure block (`ApplyOneExclusiveRelease`),
calls `m_fun` on the fixed arguments followed by `a_1, …, a_n` and returns what it returned. A
CompCert external call is one atomic transition, so this layer states the call as an external-call
rule over a base runtime `base` whose callee run is a run of the program itself in `clightModel
program base`: the exclusive rule of `extend program base` for `lean_apply_n` holds when

* the `n` applied arguments follow the closure (`arguments = closure :: applied`,
  `applied.length = n`);
* the closure block gives the callee `m_fun` and its arguments (`ApplyExclusiveCall`);
* the closure block is then freed (`ApplyOneExclusiveRelease`);
* the callee is an internal function of `program`, of the function type through which
  `lean_apply_n` calls it (`calleeFunctionType`: `fixedCount + n` object pointers to an object
  pointer);
* the callee runs in `clightModel program base` from its calling state on those arguments, in the
  memory after the free and under the stop continuation, to a returning state, emitting only empty
  traces.

The shared saturating case (a count other than 1 at byte 0 of the closure block, the
`lean_is_exclusive` test of `lean_apply_n`) keeps the closure: `lean_apply_n` increments each fixed
argument (`lean_inc`: a tagged scalar is skipped, an object's count changes as
`RefCountRuntimeLayer.IncrementMemory` by one, `FixedIncrements`), runs `lean_dec_ref` on the
closure (`DecRefRuntimeLayer.Release`), then calls `m_fun` on the fixed arguments followed by the
applied ones in the memory after that release.

The external call returns the callee's result with the empty trace. The layer is stratified: a
callee that itself applies a closure needs `base` to contain this layer over a lower base. Partial
applications (`arity > fixedCount + n`), over-applications (`arity < fixedCount + n`) and the array
convention above `closureMaxArgs` have no rule.

* `applyExternal`, `ApplyPayload`: the CompCert external function of the header declaration of
  `lean_apply_n` at a fixed arity, and the externals of that form;
* `applyOneArity`, `applyOneExternal`: the fixed arity one and the external of `lean_apply_1`;
* `arity_cases`: the sixteen fixed arities;
* `calleeFunctionType`: the function type of the callee;
* `FixedIncrements`: the increments of the fixed arguments in the shared case;
* `Call`, `extend`, `call_external`, `Call.payload`: the rules at every fixed arity, the extended
  interface, and the externals of the rules;
* `exclusive_external`: the external call of `lean_apply_n` in `extend program base` from the
  halves above.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The fixed arity one of `lean_apply_1`. -/
def applyOneArity : ClosureApplicationHeaderClight.FixedArity where
  value := 1
  positive := by decide
  bounded := by decide

/-- The CompCert external function of the header declaration of `lean_apply_n` at the fixed arity
`arity` (`n = arity.value`). -/
def applyExternal (context : ToClight.Context)
    (arity : ClosureApplicationHeaderClight.FixedArity) : Clight.ExternalFunction :=
  ToClight.externalFunction context
    (ClosureApplicationHeaderClight.fixedSpec context arity).name
    (ToClight.externalSignature
      (ClosureApplicationHeaderClight.fixedSpec context arity).arguments
      (ClosureApplicationHeaderClight.fixedSpec context arity).result
      Clight.defaultCallingConvention)

/-- The CompCert external function of `lean_apply_1`: `applyExternal` at arity one. -/
abbrev applyOneExternal (context : ToClight.Context) : Clight.ExternalFunction :=
  applyExternal context applyOneArity

/-- The external functions `lean_apply_n` of the header at the fixed arities, in the LP64 context
(a definition of the runtime model, no compilation claim). -/
def ApplyPayload (external : Clight.ExternalFunction) : Prop :=
  ∃ arity, external = applyExternal LP64ClightContext.context arity

/-- The fixed arities are `1` to `closureMaxArgs = 16`: a case split for the goals that compare the
emitted name `lean_apply_n` of `applyExternal` with other names. -/
theorem arity_cases (arity : ClosureApplicationHeaderClight.FixedArity) :
    arity.value = 1 ∨ arity.value = 2 ∨ arity.value = 3 ∨ arity.value = 4 ∨ arity.value = 5 ∨
      arity.value = 6 ∨ arity.value = 7 ∨ arity.value = 8 ∨ arity.value = 9 ∨
      arity.value = 10 ∨ arity.value = 11 ∨ arity.value = 12 ∨ arity.value = 13 ∨
      arity.value = 14 ∨ arity.value = 15 ∨ arity.value = 16 := by
  have positive := arity.positive
  have bounded := arity.bounded
  simp only [RuntimeHeaderClight.closureMaxArgs] at bounded
  omega

/--
The Clight function type through which `lean_apply_n` calls the function of a closure of arity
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
The rules of `lean_apply_n(closure, applied…)` at every fixed arity `arity` (`n = arity.value`,
`arguments = closure :: applied` with `applied.length = n`) in the saturating cases with the direct
calling convention, over the base runtime `base` of the program `program`:

* `exclusive`: the closure block gives the callee `callee` and its arguments `calleeArguments`
  (`ApplyExclusiveCall`, of arity `fixedCount + n ≤ closureMaxArgs`); `callee` points to an
  internal function `function` of `program` of type `calleeFunctionType (fixedCount + n)`;
  the free of the closure block takes `memory` to `callMemory` (`ApplyOneExclusiveRelease`); and
  `function` runs in `clightModel program base` from its calling state on `calleeArguments` under
  the stop continuation in `callMemory` to the returning state with `result` in `finalMemory`, with
  only empty traces;
* `shared`: the closure is the object at `block` with the closure tag (`ClosureTagRead`), whose
  count `count` is not 1, of arity `fixedCount + n ≤ closureMaxArgs` with `fixedCount` fixed
  arguments `fixed`
  (`closureArgumentLoads`) and the function pointer `callee`; the increments of `fixed` take
  `memory` to `incrementedMemory` (`FixedIncrements`); `lean_dec_ref` on the closure takes
  `incrementedMemory` to `callMemory` (`DecRefRuntimeLayer.Release`); and `function` runs as above
  on `fixed ++ applied` from `callMemory` to `result` in `finalMemory`.

Both calls return `result` with the empty trace.
-/
inductive Call (program : CheckedProgram) (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | exclusive
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory callMemory finalMemory : Memory.State}
      {trace : base.Trace}
      {result closure callee : Value}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      {applied calleeArguments : List Value}
      {fixedCount : Nat}
      {function : Clight.Function}
      {calleeTraces : List (clightModel program base).Trace}
      (external_eq : external = applyExternal LP64ClightContext.context arity)
      (arguments_eq : arguments = closure :: applied)
      (length_eq : applied.length = arity.value)
      (call : ApplyExclusiveCall memory closure applied callee calleeArguments fixedCount)
      (release : ApplyOneExclusiveRelease closure memory callMemory)
      (calleeLookup :
        (clightModel program base).findFunction callee = some (.internal function))
      (calleeType :
        ClightSemantics.functionType function = calleeFunctionType (fixedCount + arity.value))
      (run :
        ClightSemantics.Steps (clightModel program base)
          (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
          (.calling (.internal function) calleeArguments .stop callMemory) calleeTraces
          (.returning result .stop finalMemory))
      (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace)
      (trace_eq : trace = base.emptyTrace) :
      Call program base external arguments memory trace result finalMemory
  | shared
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory incrementedMemory callMemory finalMemory : Memory.State}
      {trace : base.Trace}
      {result callee : Value}
      {arity : ClosureApplicationHeaderClight.FixedArity}
      {applied : List Value}
      {block : Block}
      {count : UInt32}
      {fixed : List Value}
      {fixedCount : Nat}
      {function : Clight.Function}
      {calleeTraces : List (clightModel program base).Trace}
      (external_eq : external = applyExternal LP64ClightContext.context arity)
      (arguments_eq : arguments = .pointer block Offset.zero :: applied)
      (length_eq : applied.length = arity.value)
      (direct : fixedCount + arity.value ≤ RuntimeHeaderClight.closureMaxArgs)
      (countRead : memory.load .int32 block 0 = some (.int count))
      (notExclusive : count ≠ 1)
      (tagRead : ClosureTagRead memory block)
      (arityRead :
        memory.load .int16Unsigned block 16 = some (halfwordValue (fixedCount + arity.value)))
      (fixedCountRead : memory.load .int16Unsigned block 18 = some (halfwordValue fixedCount))
      (calleeRead : memory.load .int64 block 8 = some callee)
      (loads : closureArgumentLoads memory block 0 fixedCount = some fixed)
      (increments : FixedIncrements memory fixed incrementedMemory)
      (release : DecRefRuntimeLayer.Release incrementedMemory block callMemory)
      (calleeLookup :
        (clightModel program base).findFunction callee = some (.internal function))
      (calleeType :
        ClightSemantics.functionType function = calleeFunctionType (fixedCount + arity.value))
      (run :
        ClightSemantics.Steps (clightModel program base)
          (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
          (.calling (.internal function) (fixed ++ applied) .stop callMemory) calleeTraces
          (.returning result .stop finalMemory))
      (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace)
      (trace_eq : trace = base.emptyTrace) :
      Call program base external arguments memory trace result finalMemory

/-- Extend a runtime interface with the rules of `lean_apply_n`, at every fixed arity, over it. -/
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

/-- Every rule of the layer is a call of `lean_apply_n` at a fixed arity (`ApplyPayload`). -/
theorem Call.payload
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call : Call program base external arguments memory trace result finalMemory) :
    ApplyPayload external := by
  cases call with
  | exclusive external_eq => exact ⟨_, external_eq⟩
  | shared external_eq => exact ⟨_, external_eq⟩

/--
`lean_apply_n(closure, applied…)` at the fixed arity `arity` (`applied.length = arity.value`)
executes in `extend program base` with the empty trace, returning `result` in `finalMemory`, when
the closure block gives the callee and its arguments (`ApplyExclusiveCall`), the free of the
closure block takes `memory` to `callMemory`, and the callee is an internal function of type
`calleeFunctionType (fixedCount + arity.value)` that runs silently in `clightModel program base`
from its calling state in `callMemory` to `result` in `finalMemory`.
-/
theorem exclusive_external
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {memory callMemory finalMemory : Memory.State}
    {result closure callee : Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {applied calleeArguments : List Value}
    {fixedCount : Nat}
    {function : Clight.Function}
    {calleeTraces : List (clightModel program base).Trace}
    (length_eq : applied.length = arity.value)
    (call : ApplyExclusiveCall memory closure applied callee calleeArguments fixedCount)
    (release : ApplyOneExclusiveRelease closure memory callMemory)
    (calleeLookup :
      (clightModel program base).findFunction callee = some (.internal function))
    (calleeType :
      ClightSemantics.functionType function = calleeFunctionType (fixedCount + arity.value))
    (run :
      ClightSemantics.Steps (clightModel program base)
        (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
        (.calling (.internal function) calleeArguments .stop callMemory) calleeTraces
        (.returning result .stop finalMemory))
    (silent : ∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace) :
    (extend program base).externalCall (applyExternal LP64ClightContext.context arity)
      (closure :: applied) memory base.emptyTrace result finalMemory :=
  call_external
    (.exclusive rfl rfl length_eq call release calleeLookup calleeType run silent rfl)

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
