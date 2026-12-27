/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.ClosureApplication
public import CertiLean.Simulation.Header.Inline.CallSiteClosure

/-!
# Bodies that call functions on blocks they own

Every call premise of `CallsReturnFrom` (`Runtime.Header.Inline.CallSiteFrom`) asks the memory
after the call to preserve every block of the memory before it. A body that allocates a closure
with `lean_alloc_closure`, writes a fixed argument into it with `lean_closure_set` and consumes it
with `lean_apply_1` (which frees the closure block in its exclusive case) mutates and frees a
block of the calling memory, so the premise fails at the setter and at the application.
`CallsReturnOwned` (`Runtime.Header.Inline.CallSiteFrom`) states the call contract over a set
`owned` of blocks of the frame (`PreservesBlocksOutside`, `Runtime.Header.Inline.FrameOwned`);
this module gives its callee contract and the calls of the closure layer.

* `callReturnsFrom_of_callsReturnOwned_at`: the callee contract from one calling memory: a body
  that `CallsReturnOwned` `w`, after every entry from that memory, with the owned set of the blocks
  `passed` by the caller (valid in the calling memory) and the blocks allocated after the entry
  returns `w` from that memory to a memory that preserves its blocks outside `passed`;
  `callReturnsFrom_of_callsReturnOwned`: the same from every entry;
  `computes_of_callsReturnOwned`: with no passed block, the call `Computes` `w` (the entry blocks
  and the locals are the protected frame of the caller); `CallsReturnOwned.callPassing`: the call
  of an internal function on owned blocks that the caller hands over, such as a closure it built.
* `CallsReturnOwned.setter`, `CallsReturnOwned.applyOneExclusive`: the calls of
  `lean_closure_set` on an owned closure block and of the exclusive saturating `lean_apply_1` on
  an owned closure block, which frees it (the call of `lean_alloc_closure` preserves every block:
  `CallsReturnOwned.externalPreserving` with `allocation_externalCall`).
* `CallsReturnOwned.incRef`, `CallsReturnOwned.applyOneShared`: the calls of `lean_inc` on an
  owned block (a store of its count) and of the shared saturating `lean_apply_1` on an owned
  closure block (the increments of its fixed arguments, the `lean_dec_ref` of the block and the
  run of the callee), with the preservation leaves
  `PreservesBlocksOutside.incrementMemory`, `PreservesBlocksOutside.fixedIncrements` and
  `PreservesBlocksOutside.release_of_lt` (a `lean_dec_ref` of a count above 1 is a store).
  These are frame theorems: they say which blocks a call may change, not that a result is a
  valid object.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

namespace State.PreservesBlocksOutside

variable {owned : Block → Prop}

/-- An increment of the count of a block that is fresh for the earlier memory or owned
(`RefCountRuntimeLayer.IncrementMemory`) keeps the preservation outside `owned`. -/
theorem incrementMemory {earlier memory later : State} {block : Block} {n : USize}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock block ∨ owned block)
    (increment : Runtime.RefCountRuntimeLayer.IncrementMemory memory block n later) :
    earlier.PreservesBlocksOutside owned later := by
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
  · exact preservation.store exempt stored
  · exact preservation

/-- The increments of the fixed arguments of a shared closure
(`ClosureApplicationRuntimeLayer.FixedIncrements`) whose object blocks are fresh for the earlier
memory or owned keep the preservation outside `owned`. -/
theorem fixedIncrements {earlier memory later : State} {fixed : List Value}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ∀ block, Value.pointer block Offset.zero ∈ fixed →
      ¬ earlier.validBlock block ∨ owned block)
    (increments : Runtime.ClosureApplicationRuntimeLayer.FixedIncrements memory fixed later) :
    earlier.PreservesBlocksOutside owned later := by
  induction increments with
  | nil => exact preservation
  | scalar _ _ ih =>
    exact ih preservation fun block member => exempt block (List.mem_cons_of_mem _ member)
  | object increment _ ih =>
    exact ih (preservation.incrementMemory (exempt _ List.mem_cons_self) increment)
      fun block member => exempt block (List.mem_cons_of_mem _ member)

/-- `lean_dec_ref` on a block that is fresh for the earlier memory or owned, whose count is
above 1, keeps the preservation outside `owned` (`Release.decrement`: a store of the count). -/
theorem release_of_lt {earlier memory later : State} {block : Block} {rc : Int32}
    (preservation : earlier.PreservesBlocksOutside owned memory)
    (exempt : ¬ earlier.validBlock block ∨ owned block)
    (count : Runtime.DecRef.CountAt memory block Offset.zero rc) (above : 1 < rc)
    (release : Runtime.DecRefRuntimeLayer.Release memory block later) :
    earlier.PreservesBlocksOutside owned later := by
  cases release with
  | decrement _ _ store => exact preservation.store exempt store
  | cold count' notAbove _ _ =>
    cases Runtime.DecRef.CountAt.unique count count'
    exact absurd above notAbove
  | persistent count' =>
    cases Runtime.DecRef.CountAt.unique count count'
    exact absurd above (by decide)

end State.PreservesBlocksOutside

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- **The callee contract on passed blocks, from one calling memory.** Let the parameter and
local variable names of `function` be duplicate-free, its parameters have by-value types and be as
many as `arguments`, `arguments` be canonical for the parameter types, and every value that the
reader `var` reads be the argument of its parameter (`ParameterValueMember`) or, at a name that is
no parameter or local variable, the global of that name (`GlobalRead`, such as the code pointer
of a closure the body allocates). Let `passed` be a set of blocks valid in `memory` (the blocks
the caller hands over, such as an owned closure).
When, after every Clight1 entry of `function` on `arguments` from `memory` into `locals` with the
memory `bodyMemory`, the body `CallsReturnOwned` `w` with no pending statement from some predicate
that holds of `bodyMemory`, `var` and the entry temporaries, at the owned set of the blocks of
`passed` and the blocks from the frontier of `bodyMemory` on, then the call of `function` on
`arguments` from `memory` returns `w` (`CallReturnsFrom`) in a memory that preserves the blocks of
`memory` outside `passed`. The body may use what `memory` holds, such as the closure object at a
passed block. -/
theorem callReturnsFrom_of_callsReturnOwned_at {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (passed : Concrete.Block → Prop)
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments ∨
        x ∉ (function.parameters ++ function.variables).map Prod.fst ∧
          GlobalRead program runtime x t u)
    (memory : Memory.State) (passedValid : ∀ block, passed block → memory.validBlock block)
    (body : ∀ {locals entryTemps bodyMemory},
      FunctionEntry1 (clightModel program runtime) (allocator program runtime) function arguments
        memory locals entryTemps bodyMemory →
      ∃ S : Memory.State →
          (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
            TempEnvironment (clightModel program runtime) → Prop,
        S bodyMemory var entryTemps ∧
          CallsReturnOwned program runtime function locals
            (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
            function.body [] S w) :
    ∃ finalMemory, memory.PreservesBlocksOutside passed finalMemory ∧
      CallReturnsFrom program runtime function arguments memory finalMemory w := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime function arguments memory namesNodup byValue
      length_eq
  obtain ⟨S, hS, derivation⟩ := body entry
  have allocated := Memory.functionEntry_localAllocationInvariant program runtime entry
  have entryPreservation := Memory.functionEntry_preservesExistingBlocks program runtime entry
  classical
  let names := (function.parameters ++ function.variables).map Prod.fst
  have frame := ((FrameMemory.ofFunctionEntry entry byValue casted
    (var := fun x t => if x ∈ names then var x t else none) fun {x t u} h => by
      by_cases member : x ∈ names
      · simp only [member, ite_true] at h
        exact (reads h).resolve_right fun global => global.1 member
      · simp only [member, ite_false, reduceCtorEq] at h).toOwned
    (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
    (fun {_ block _} lookup inside => by
      rcases inside with inside | fresh
      · exact functionEntryPreexistingBlockDistinctFromLocals program runtime entry
          (passedValid block inside) lookup rfl
      · have valid := allocated.blockValid lookup
        unfold Memory.State.validBlock at valid
        omega)).withGlobals fun {x t u} h => by
      by_cases member : x ∈ names
      · exact .inl (by simp only [member, ite_true]; exact h)
      · rcases reads h with parameter | ⟨absent, global⟩
        · exact absurd (List.mem_map_of_mem (f := Prod.fst)
            (List.mem_append_left _ (mem_of_parameterValueMember parameter))) member
        · exact .inr ⟨entry.localAbsent absent, global⟩
  obtain ⟨finalMemory, preservation, run⟩ := derivation.steps entry hS frame
  refine ⟨finalMemory, preservation.mono fun block valid inside => ?_, fun continuation => ?_⟩
  · rcases inside with inside | fresh
    · exact inside
    · have frontier := entryPreservation.frontierMonotone
      unfold Memory.State.validBlock at valid
      omega
  · obtain ⟨traces, steps⟩ := run continuation
    exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

/-- **The callee contract on passed blocks.** Let the parameter and local variable names of
`function` be duplicate-free, its parameters have by-value types and be as many as `arguments`,
`arguments` be canonical for the parameter types, and every value that the reader `var` reads be
the argument of its parameter (`ParameterValueMember`) or, at a name that is no parameter or local
variable, the global of that name (`GlobalRead`). Let `passed` be a set of blocks valid in
`memory` (the blocks the caller hands over, such as an owned closure). When, after every Clight1
entry of `function` on `arguments` into `locals` with the memory `bodyMemory`, the body
`CallsReturnOwned` `w` with no pending statement from some predicate that holds of `bodyMemory`,
`var` and the entry temporaries, at the owned set of the blocks of `passed` and the blocks from
the frontier of `bodyMemory` on, then the call of `function` on `arguments` from `memory` returns
`w` (`CallReturnsFrom`) in a memory that preserves the blocks of `memory` outside `passed`. -/
theorem callReturnsFrom_of_callsReturnOwned {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (passed : Concrete.Block → Prop)
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments ∨
        x ∉ (function.parameters ++ function.variables).map Prod.fst ∧
          GlobalRead program runtime x t u)
    (body : ∀ {initialMemory locals entryTemps bodyMemory},
      FunctionEntry1 (clightModel program runtime) (allocator program runtime) function arguments
        initialMemory locals entryTemps bodyMemory →
      ∃ S : Memory.State →
          (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
            TempEnvironment (clightModel program runtime) → Prop,
        S bodyMemory var entryTemps ∧
          CallsReturnOwned program runtime function locals
            (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
            function.body [] S w)
    (memory : Memory.State) (passedValid : ∀ block, passed block → memory.validBlock block) :
    ∃ finalMemory, memory.PreservesBlocksOutside passed finalMemory ∧
      CallReturnsFrom program runtime function arguments memory finalMemory w :=
  callReturnsFrom_of_callsReturnOwned_at passed namesNodup byValue length_eq casted reads memory
    passedValid fun entry => body entry

/-- **Bodies that own the blocks they allocate.** Under the premises of
`computes_of_callsReturnFrom`, when after every Clight1 entry the body `CallsReturnOwned` `w` with
no pending statement from some predicate that holds of the entry state, at the owned set of the
blocks from the frontier of the entry memory on (every block the body allocates), the call of
`function` on `arguments` `Computes` `w`: the protected frame of the caller, the blocks of the
memory before the entry, is preserved (`callReturnsFrom_of_callsReturnOwned` with no passed
block). Besides the arguments of the parameters, `var` may read globals (`GlobalRead`) at names
that are no parameter or local variable, such as the code pointer of a closure the body
allocates. -/
theorem computes_of_callsReturnOwned {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {arguments : List (clightModel program runtime).Value} {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments ∨
        x ∉ (function.parameters ++ function.variables).map Prod.fst ∧
          GlobalRead program runtime x t u)
    (body : ∀ {initialMemory locals entryTemps bodyMemory},
      FunctionEntry1 (clightModel program runtime) (allocator program runtime) function arguments
        initialMemory locals entryTemps bodyMemory →
      ∃ S : Memory.State →
          (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
            TempEnvironment (clightModel program runtime) → Prop,
        S bodyMemory var entryTemps ∧
          CallsReturnOwned program runtime function locals
            (fun block => bodyMemory.nextBlock.toNat ≤ block.toNat) function.body [] S w) :
    Computes program runtime function arguments w := by
  intro memory
  obtain ⟨finalMemory, preservation, run⟩ :=
    callReturnsFrom_of_callsReturnOwned (fun _ => False) namesNodup byValue length_eq casted
      reads (fun entry => by
        obtain ⟨S, hS, derivation⟩ := body entry
        exact ⟨S, hS, by simpa only [false_or] using derivation⟩)
      memory fun _ inside => inside.elim
  exact ⟨finalMemory, preservation.preservesExistingBlocks fun _ _ inside => inside, run⟩

/-- **The call of an internal function on blocks the caller owns.** Let `identifier` name the
internal definition `callee` (`CallTarget`), whose parameter and local variable names are
duplicate-free and whose parameters have by-value types. When from every state of `S` the
arguments `args` evaluate to some `vs` (as many as the parameters of `callee` and canonical for
their types), the reader `calleeVar` reads only arguments of their parameters, every block of a
set `passed` is owned and valid, after every Clight1 entry of `callee` on `vs` from the memory
its body `CallsReturnOwned` some `v` at the owned set of the blocks of `passed` and of the
blocks from the frontier of the entry memory on (`callReturnsFrom_of_callsReturnOwned_at`), and
every memory that preserves the blocks outside `passed` gives, with `v` in `result`, a state of
`S'`, from which the pending statements return `w`, then the call followed by `pending` returns
`w` from every state of `S`, at the owned set `owned`: the callee may write into or free the
passed blocks, such as a closure that the caller built and hands over. -/
theorem CallsReturnOwned.callPassing {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function callee : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result identifier : Clight.Ident} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (target : CallTarget program function identifier callee)
    (namesNodup : ((callee.parameters ++ callee.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ callee.parameters, ClightSemantics.ByValueType parameter.2)
    (hcall : ∀ memory var temps, S memory var temps →
      ∃ (vs : List (clightModel program runtime).Value) (passed : Concrete.Block → Prop)
        (calleeVar : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
        (v : (clightModel program runtime).Value),
        evalArgs? (clightModel program runtime) var temps memory args
            (callee.parameters.map Prod.snd) = some vs ∧
          callee.parameters.length = vs.length ∧
          ParametersCasted (clightModel program runtime) callee.parameters vs ∧
          (∀ {x t u}, calleeVar x t = some u →
            ParameterValueMember x t u callee.parameters vs) ∧
          (∀ block, passed block → owned block ∧ memory.validBlock block) ∧
          (∀ {calleeLocals entryTemps bodyMemory},
            FunctionEntry1 (clightModel program runtime) (allocator program runtime) callee vs
              memory calleeLocals entryTemps bodyMemory →
            ∃ T : Memory.State →
                (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
                  TempEnvironment (clightModel program runtime) → Prop,
              T bodyMemory calleeVar entryTemps ∧
                CallsReturnOwned program runtime callee calleeLocals
                  (fun block => passed block ∨ bodyMemory.nextBlock.toNat ≤ block.toNat)
                  callee.body [] T v) ∧
          ∀ finalMemory, memory.PreservesBlocksOutside passed finalMemory →
            S' finalMemory var (temps.set result v))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call (some result) (.variable identifier (ClightSemantics.functionType callee)) args)
      pending S w :=
  .call target
    (fun memory var temps hS => by
      obtain ⟨vs, passed, calleeVar, v, evaluated, length_eq, casted, reads, inside, body, next⟩ :=
        hcall memory var temps hS
      obtain ⟨finalMemory, preservation, run⟩ :=
        callReturnsFrom_of_callsReturnOwned_at passed namesNodup byValue length_eq casted
          (fun h => .inl (reads h)) memory (fun block member => (inside block member).2) body
      exact ⟨vs, v, finalMemory, evaluated,
        preservation.mono fun block _ member => (inside block member).1, run,
        next finalMemory preservation⟩)
    hrest

/-- **The call of `lean_closure_set` on an owned closure block.** Let `runtime` include the
closure layer and `identifier` name the external definition of `lean_closure_set`, with
`index < numFixed < 2 ^ 16`. When from every state of `S` the arguments `args` evaluate to the
pointer to an owned block `block`, the index and some `argument`, the block has the closure tag
in its header word and the fixed count `numFixed`, the slot `index` is writable, and the memory
after the store of `argument` into the slot is, with `result` set to `.undefined`, a state of
`S'`, from which the pending statements return `w`, then the call followed by `pending` returns
`w` from every state of `S`: the store changes the owned block only. -/
theorem CallsReturnOwned.setter {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value} {index numFixed : Nat}
    (includes : Concrete.Runtime.ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (indexFit : index < numFixed) (numFixedFit : numFixed < 2 ^ 16)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (carrier : UInt32) (argument : Concrete.Value),
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
            some [.pointer block Concrete.Offset.zero,
              Concrete.Runtime.constructorNaturalValue index, argument] ∧
          owned block ∧
          memory.load .int32 block 4 = some (.int carrier) ∧
          Memory.extractBitfield .i32 .unsigned 24 8 carrier =
            UInt32.ofNat Concrete.Runtime.closureTag ∧
          memory.load .int16Unsigned block 18 = some (Concrete.Runtime.halfwordValue numFixed) ∧
          memory.validAccess .int64 block (Concrete.Runtime.closureArgumentOffset index)
            .writable = true ∧
          ∀ stored,
            memory.store .int64 block (Concrete.Runtime.closureArgumentOffset index) argument =
                some stored →
              S' stored var (setOptionalTemp result .undefined temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨block, carrier, argument, evaluated, inside, headerRead, tagRead, fixedCountRead,
      writable, next⟩ := hargs memory var temps hS
    obtain ⟨stored, storedEquation⟩ :=
      Memory.State.store_exists_of_validAccess memory .int64 block _ argument writable
    exact ⟨_, evaluated, runtime.emptyTrace, stored, .undefined,
      (Memory.State.PreservesBlocksOutside.refl owned memory).store (.inr inside) storedEquation,
      includes.setter indexFit numFixedFit headerRead tagRead fixedCountRead storedEquation,
      next stored storedEquation⟩) hrest

/-- **The exclusive call of `lean_apply_1` on an owned closure block.** At the runtime
`ClosureApplicationRuntimeLayer.extend program base`, let `identifier` name the external
definition of `lean_apply_1`. When from every state of `S` the arguments `args` evaluate to an
owned closure `.pointer block 0` and some `argument`, the closure gives the callee and its
arguments in the exclusive saturating case (`ApplyExclusiveCall`), the free of the closure block
succeeds, the callee is an internal function of the callee type, it runs silently in
`clightModel program base` from its calling state in the memory after the free to some `v` in a
memory that preserves the blocks of that memory outside `owned` and is, with `v` in `result`, a
state of `S'`, from which the pending statements return `w`, then the call followed by `pending`
returns `w` from every state of `S`: the application frees the owned closure block. -/
theorem CallsReturnOwned.applyOneExclusive {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program
        (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)).Value) →
        TempEnvironment (clightModel program
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)) → Prop}
    {w : (clightModel program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)).Value}
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hcall : ∀ memory var temps, S memory var temps →
      ∃ (closure argument callee : Concrete.Value) (calleeArguments : List Concrete.Value)
        (fixedCount : Nat) (calleeFunction : Clight.Function) (block : Concrete.Block),
        evalArgs? (clightModel program
            (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))
            var temps memory args argumentTypes = some [closure, argument] ∧
          closure = .pointer block Concrete.Offset.zero ∧ owned block ∧
          Concrete.Runtime.ApplyExclusiveCall memory closure [argument] callee calleeArguments
            fixedCount ∧
          (clightModel program base).findFunction callee = some (.internal calleeFunction) ∧
          ClightSemantics.functionType calleeFunction =
            Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType (fixedCount + 1) ∧
          ∃ (v : Concrete.Value) (callMemory finalMemory : Memory.State)
            (calleeTraces : List (clightModel program base).Trace),
            memory.mallocFree block = some callMemory ∧
              Steps (clightModel program base)
                (FunctionEntry1 (clightModel program base) (allocator program base))
                (.calling (.internal calleeFunction) calleeArguments .stop callMemory)
                calleeTraces (.returning v .stop finalMemory) ∧
              (∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace) ∧
              callMemory.PreservesBlocksOutside owned finalMemory ∧
              S' finalMemory var (setOptionalTemp result v temps))
    (hrest : CallsReturnOwned program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base) function locals owned
      .skip pending S' w) :
    CallsReturnOwned program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)
      function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨closure, argument, callee, calleeArguments, fixedCount, calleeFunction, block,
      evaluated, closure_eq, inside, call, lookup, calleeType, v, callMemory, finalMemory,
      calleeTraces, freeing, run, silent, preservation, next⟩ := hcall memory var temps hS
    exact ⟨_, evaluated, base.emptyTrace, finalMemory, v,
      ((Memory.State.PreservesBlocksOutside.refl owned memory).mallocFree (.inr inside)
        freeing).trans preservation,
      Concrete.Runtime.ClosureApplicationRuntimeLayer.exclusive_external rfl call
        ⟨block, closure_eq, freeing⟩ lookup calleeType run silent,
      next⟩) hrest

/-- **The call of `lean_inc` or `lean_inc_ref` on an owned block.** When the argument is the
pointer to an owned block `block` whose count word `rc` is writable, the call applies
`RcModel.incRefN rc 1` to the count (`RefCountRuntimeLayer.IncrementMemory` at `n = 1`,
`RefCountRuntimeLayer.exists_incrementMemory`): it stores the new count, or leaves the memory as
it is when the count does not change (the persistent count 0, `RcModel.incRefN_zero`, and every
count that is not single-threaded and that the unsigned sticky test rejects,
`RcModel.incRefN_of_not_gt_sticky`). Either way the blocks outside `owned` are preserved, and the
call returns no value. -/
theorem CallsReturnOwned.incRef {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result : Option Clight.Ident}
    {identifier : Clight.Ident} {external : Clight.ExternalFunction}
    {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (includes : Concrete.Runtime.RefCountRuntimeLayer.Includes runtime)
    (external_eq :
      external = Concrete.Runtime.RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
          "lean_inc" ∨
        external = Concrete.Runtime.RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
          "lean_inc_ref")
    (target : ExternalTarget program function identifier external argumentTypes resultType
      convention)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (rc : Int32),
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
            some [.pointer block Concrete.Offset.zero] ∧
          owned block ∧
          Concrete.Runtime.DecRef.CountAt memory block Concrete.Offset.zero rc ∧
          memory.validAccess .int32 block 0 .writable = true ∧
          ∀ later, Concrete.Runtime.RefCountRuntimeLayer.IncrementMemory memory block 1 later →
            S' later var (setOptionalTemp result .undefined temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨block, rc, evaluated, inside, count, writable, next⟩ := hargs memory var temps hS
    obtain ⟨later, increment⟩ :=
      Concrete.Runtime.RefCountRuntimeLayer.exists_incrementMemory (n := 1) count writable
    exact ⟨_, evaluated, runtime.emptyTrace, later, .undefined,
      (Memory.State.PreservesBlocksOutside.refl owned memory).incrementMemory (.inr inside)
        increment,
      includes.call (.heapInc external_eq increment),
      next later increment⟩) hrest

/-- **The shared call of `lean_apply_1` on an owned closure block.** When the arguments are the
pointer to an owned block `block` of count `count ≠ 1` with the closure tag and `argument`, the
block has the arity `fixedCount + 1 ≤ closureMaxArgs`, the fixed arguments `fixed` (whose object
blocks are
owned) and the callee pointer `callee` of the internal function `calleeFunction` of the base
runtime, and the increments of `fixed`, the `lean_dec_ref` of `block`
(`DecRefRuntimeLayer.Release`) and then the silent run of `calleeFunction` on
`fixed ++ [argument]` preserve the blocks outside `owned`, the call returns the result `v` of the
callee (`ClosureApplicationRuntimeLayer.Call.shared`). -/
theorem CallsReturnOwned.applyOneShared {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment
      (clightModel program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program
        (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)).Value) →
        TempEnvironment (clightModel program
          (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)) → Prop}
    {w : (clightModel program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)).Value}
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hcall : ∀ memory var temps, S memory var temps →
      ∃ (argument callee : Concrete.Value) (block : Concrete.Block) (count : UInt32)
        (fixed : List Concrete.Value) (fixedCount : Nat) (calleeFunction : Clight.Function),
        evalArgs? (clightModel program
            (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base))
            var temps memory args argumentTypes =
          some [.pointer block Concrete.Offset.zero, argument] ∧ owned block ∧
          fixedCount + 1 ≤ RuntimeHeaderClight.closureMaxArgs ∧
          memory.load .int32 block 0 = some (.int count) ∧ count ≠ 1 ∧
          Concrete.Runtime.ClosureTagRead memory block ∧
          memory.load .int16Unsigned block 16 =
            some (Concrete.Runtime.halfwordValue (fixedCount + 1)) ∧
          memory.load .int16Unsigned block 18 = some (Concrete.Runtime.halfwordValue fixedCount) ∧
          memory.load .int64 block 8 = some callee ∧
          Concrete.Runtime.closureArgumentLoads memory block 0 fixedCount = some fixed ∧
          (∀ fixedBlock, Concrete.Value.pointer fixedBlock Concrete.Offset.zero ∈ fixed →
            owned fixedBlock) ∧
          (clightModel program base).findFunction callee = some (.internal calleeFunction) ∧
          ClightSemantics.functionType calleeFunction =
            Concrete.Runtime.ClosureApplicationRuntimeLayer.calleeFunctionType (fixedCount + 1) ∧
          ∃ (v : Concrete.Value) (incrementedMemory callMemory finalMemory : Memory.State)
            (calleeTraces : List (clightModel program base).Trace),
            Concrete.Runtime.ClosureApplicationRuntimeLayer.FixedIncrements memory fixed
                incrementedMemory ∧
              Concrete.Runtime.DecRefRuntimeLayer.Release incrementedMemory block callMemory ∧
              incrementedMemory.PreservesBlocksOutside owned callMemory ∧
              Steps (clightModel program base)
                (FunctionEntry1 (clightModel program base) (allocator program base))
                (.calling (.internal calleeFunction) (fixed ++ [argument]) .stop callMemory)
                calleeTraces (.returning v .stop finalMemory) ∧
              (∀ calleeTrace ∈ calleeTraces, calleeTrace = base.emptyTrace) ∧
              callMemory.PreservesBlocksOutside owned finalMemory ∧
              S' finalMemory var (setOptionalTemp result v temps))
    (hrest : CallsReturnOwned program
      (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base) function locals owned
      .skip pending S' w) :
    CallsReturnOwned program (Concrete.Runtime.ClosureApplicationRuntimeLayer.extend program base)
      function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨argument, callee, block, count, fixed, fixedCount, calleeFunction, evaluated, inside,
      direct, countRead, notExclusive, tagRead, arityRead, fixedCountRead, calleeRead, loads,
      fixedOwned, lookup, calleeType, v, incrementedMemory, callMemory, finalMemory, calleeTraces,
      increments, release, releasePreservation, run, silent, calleePreservation, next⟩ :=
        hcall memory var temps hS
    exact ⟨_, evaluated, base.emptyTrace, finalMemory, v,
      (((Memory.State.PreservesBlocksOutside.refl owned memory).fixedIncrements
        (fun fixedBlock member => .inr (fixedOwned fixedBlock member)) increments).trans
        releasePreservation).trans calleePreservation,
      Concrete.Runtime.ClosureApplicationRuntimeLayer.call_external
        (.shared rfl rfl rfl direct countRead notExclusive tagRead arityRead fixedCountRead
          calleeRead loads increments release lookup calleeType run silent rfl),
      next⟩) hrest

end CertiLean.Runtime.Header.Inline
