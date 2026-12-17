/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTagRun
import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
import CertiLean.Simulation.Concrete.Closure.Projection
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Concrete.Heap.HeaderSteps
import CertiLean.Tactic.Axioms

/-!
# The counted closure call at the further entry premise `OtherHeaders`

`OtherHeaders`, the header tags of the heap objects other than constructors, is a further entry
premise of `ClosureCountedRecursiveWith` that the counted closure call
`CountedClightCallRunAboveTo.of_closureCountedRecursiveWith` takes from its callers:

* it survives target-only activity that preserves every existing block
  (`OtherHeaders.keepsPreserveTarget`), and it reads the source state only through its heap, the
  two laws that the call asks of every further entry premise;
* every `ClosureCountedRecursive` simulation is a `ClosureCountedRecursiveWith` simulation at
  `[OtherHeaders]` (`LocatedRecursiveWith.append_entryPremises`: `ClosureCountedRecursive` is
  `ClosureCountedRecursiveWith` at `[]`);
* so the counted call of every generated function whose body has such a simulation runs from
  every caller memory with the counts, the closure blocks and `OtherHeaders`;
* an object `cases` with no alternative on a discriminant of any kind has the closure simulation
  at `[OtherHeaders]` (`ClosureCountedRecursiveWith.objectTagOthers`), at the fact that every
  value of the discriminant is a tagged scalar below `2^32` or a heap object of any kind, which
  holds at a closure, a string or a big number as well as at a constructor. It is the general
  step `ClosureCountedRecursiveWith.objectTag` at one callee proof of `lean_obj_tag`; at a
  constructor discriminant the step holds with the callee proof `ObjectTagCalleeRuns.of_shape`;
* `OtherHeaders` survives the count write of a non-final decrement and the release cascade
  (`OtherHeaders.keepsDecrement`, `.keepsRelease`), so a decrement in front of a body with the
  closure simulation at `[OtherHeaders]` has it at `[OtherHeaders]`
  (`ClosureCountedRecursiveWith.decCall`), at the fact that the decremented local is
  `DecrementReady`.
* `OtherHeaders` also survives the erasure of a live source object, the free of a block that holds
  no live source object and a source increment with its target effect (`OtherHeaders.keepsErase`,
  `.keepsFree`, `.keepsIncrementZero`), so a known decrement (`lean_dec_ref_known`,
  `ClosureCountedRecursiveWith.decKnownCall`) and a nonpersistent increment at headroom 0
  (`ClosureCountedRecursiveWith.incZero`) in front of such a body have it at `[OtherHeaders]`.
* `OtherHeaders` survives a `let` run as a call and the assignment of a local block
  (`OtherHeaders.keepsLetAssign`), so a field projection `let y := x.i` with an object-represented
  destination (`ClosureCountedRecursiveWith.projectionLet`) in front of such a body has it at
  `[OtherHeaders]`.
* a closure application `let x := f y₁ … yₙ` of an object type in front of such a body has it at
  `[OtherHeaders]` (`ClosureCountedRecursiveWith.closureApplicationLet`), from the application
  contract at `[OtherHeaders]` (`CountedApplicationsRefineWith`), by the two laws above;
* the contract at `[OtherHeaders]` holds for the saturating applications of every call relation
  whose callees compute from the calling state back to it and keep the caller's locals
  (`countedApplicationsRefineWith` after `CalleesRunWith.of_computes`), by the laws of the
  increments, the decrement and the release above.
* so the counted call of every generated function whose body is certified by
  `ClosureCasesReadyWith` (object `cases`, reference counts and field projections in front of
  closure applications) runs from every caller memory with the counts, the closure blocks and
  `OtherHeaders`, from the contract at `[OtherHeaders]`
  (`ClosureCasesReadyWith.closureCountedCallRunToWith`, at the laws above and the heap law of the
  call), and so from callees that compute, whose contract at `[OtherHeaders]` is derived as above.
* a body certified by `ClosureCasesReadyOn` with object `cases` on owned or borrowed locals of
  any kind (`kinded`, `ClosureCasesReadyOn.objectCasesKinded`) has the closure simulation at
  `[OtherHeaders]` (`ClosureCasesReadyOn.closureCountedRecursiveOn`): its premise that an entry
  premise gives `OtherHeaders` holds there. Such a `cases` on an owned local is certified with no
  tagged local, and `KindedBounded` holds at a local whose value is a heap value, whether or not
  the state holds its object.
* so the counted call of every generated function whose body is certified by
  `ClosureCasesReadyOn` at the parameters that `kinded` selects runs from every caller memory with
  the counts, the closure blocks and `OtherHeaders`, from the contract at `[OtherHeaders]`, when
  the arguments of those parameters are tagged scalars below `2^32` or heap values
  (`ClosureCasesReadyOn.closureCountedCallRunToOn`). That premise holds at every list of heap
  values, at every selection of the parameters.

Each statement holds for every program, runtime, generated callee, body and caller; the object
`cases` at every runtime with the `lean_obj_tag` slice and every discriminant of object type, and
the reference-count steps at every runtime with the reference-count layer and every local.
-/

namespace CertiLeanTest.Closure.HeaderPremises

open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The entry premise `OtherHeaders` of a world, a source state and a target memory. -/
abbrev otherHeaders : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  fun allocation state memory => OtherHeaders allocation.embedding state.heap memory

/-- `OtherHeaders` survives target-only activity that preserves every existing block. -/
theorem preserves : ∀ premise ∈ [otherHeaders], KeepsPreserveTarget premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsPreserveTarget

/-- `OtherHeaders` reads the source state only through its heap. -/
theorem heaps :
    ∀ premise ∈ [otherHeaders], ∀ ⦃allocation : BlockAllocation⦄
      ⦃source later : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
      premise allocation source memory → later.heap = source.heap →
        premise allocation later memory := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  intro _ _ later _ others same
  show OtherHeaders _ later.heap _
  rw [same]
  exact others

/-- The counted call of every generated function whose body has a `ClosureCountedRecursive`
simulation, from every caller memory with the counts, the closure blocks and `OtherHeaders`. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Lean.Name → Value}
    {headroom finalHeadroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (CountedResultRelation program runtime primitives projectionIds .stop entryLocals
                rootAllocation finalHeadroom))
            code headroom fact callee.code)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ [otherHeaders], premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallRunAboveTo.of_closureCountedRecursiveWith callee above
    (fun entryLocals entry rootAllocation reserved rootMemory => by
      have simulation := recursive entryLocals entry rootAllocation reserved rootMemory
      unfold ClosureCountedRecursive at simulation
      exact LocatedRecursiveWith.append_entryPremises [otherHeaders] simulation)
    preserves heaps bound typed entryFact execution

/-- An object `cases` with no alternative on a discriminant of any kind has the closure simulation
at `[OtherHeaders]`, at the fact that every value of the discriminant is a tagged scalar below
`2^32` or a heap object of any kind. -/
example {program : CheckedProgram} {base : Runtime.Interface} {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Lean.Name} {resultType : Lean.Expr} {discriminant : Lean.FVarId}
    {discriminantType : Lean.Expr} {code : Lean.Name → Value} {headroom : Nat}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true) :
    ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code headroom
      (fun sourceState => ∀ value, sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value)
      [otherHeaders] (.cases (.mk typeName resultType discriminant ⟨[]⟩)) :=
  ClosureCountedRecursiveWith.objectTagOthers slice identifier leanObjectType compatibility
    objectTagAbsent discriminantLookup objectType (List.mem_singleton_self _)
    (fun _ _ _ others => others) (fun _ _ holds read => holds _ read) preserves
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- An object `cases` with no alternative on a constructor discriminant has the closure simulation
at `[OtherHeaders]`, at the fact that every value of the discriminant is a constructor value: the
general step `ClosureCountedRecursiveWith.objectTag` at the callee proof of constructor
discriminants, `ObjectTagCalleeRuns.of_shape`, which holds at every list of premises. -/
example {program : CheckedProgram} {base : Runtime.Interface} {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Lean.Name} {resultType : Lean.Expr} {discriminant : Lean.FVarId}
    {discriminantType : Lean.Expr} {code : Lean.Name → Value} {headroom : Nat}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true) :
    ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code headroom
      (fun sourceState => ∀ value, sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
      [otherHeaders] (.cases (.mk typeName resultType discriminant ⟨[]⟩)) :=
  ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType compatibility
    objectTagAbsent discriminantLookup objectType
    (.of_shape slice fun _ _ holds read => holds _ read) preserves
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- `OtherHeaders` survives a non-final source decrement and its count write. -/
theorem decrements : ∀ premise ∈ [otherHeaders], KeepsDecrement premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsDecrement

/-- `OtherHeaders` survives the source erasure of a heap object and the free of a range of its
block. -/
theorem releases : ∀ premise ∈ [otherHeaders], KeepsRelease premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsRelease

/-- `OtherHeaders` survives the source erasure of a heap object with no target write. -/
theorem erases : ∀ premise ∈ [otherHeaders], KeepsErase premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsErase

/-- `OtherHeaders` survives the free of a range of a block that holds no live source object. -/
theorem frees : ∀ premise ∈ [otherHeaders], KeepsFree premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsFree

/-- `OtherHeaders` survives a source increment and its target effect. -/
theorem increments : ∀ premise ∈ [otherHeaders], KeepsIncrementZero premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsIncrementZero

/-- `OtherHeaders` survives a `let` run as a call and the assignment of a local block. -/
theorem letAssigns : ∀ premise ∈ [otherHeaders], KeepsLetAssign premise := by
  intro premise member
  rcases List.mem_singleton.mp member with rfl
  exact OtherHeaders.keepsLetAssign

/-- A decrement `dec x 1 check false none` in front of a body with the closure simulation at
`[OtherHeaders]` has the closure simulation at `[OtherHeaders]`, at the fact that `x` is
`DecrementReady`. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Lean.Name → Value} {headroom : Nat}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : Lean.FVarId} {check closures : Bool}
    {cells : List CertiLean.Runtime.Address} {next : Lean.Compiler.LCNF.Code .impure}
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom (fun _ => True) [otherHeaders]
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom
      (fun source => DecrementReady objectId source closures cells) [otherHeaders]
      (.dec objectId 1 check false none next) :=
  ClosureCountedRecursiveWith.decCall includes decrementRefinement checkedProgramInput header
    functionNames (fun ready => ready) (fun _ _ _ => trivial) decrements releases preserves
    nextRecursive

/-- A known decrement `dec x 1 check false (some objects)` with `objects < 2^32` in front of a body
with the closure simulation at `[OtherHeaders]` has the closure simulation at `[OtherHeaders]`, at
the fact that the worklist of every heap object that `x` names is `ReleaseReady`. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Lean.Name → Value} {headroom objects : Nat}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : Lean.FVarId} {check closures : Bool} {next : Lean.Compiler.LCNF.Code .impure}
    (fit : objects < 2 ^ 32)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom (fun _ => True) [otherHeaders]
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom
      (fun source => ∀ address, source.read objectId = some (.heap address) →
        CertiLean.Runtime.ReleaseReady source [.heap address] closures)
      [otherHeaders] (.dec objectId 1 check false (some objects) next) :=
  ClosureCountedRecursiveWith.decKnownCall includes decrementRefinement checkedProgramInput header
    directTarget functionNames fit (fun ready read => ready _ read) (fun _ _ _ => trivial)
    decrements releases erases frees preserves nextRecursive

/-- An increment `inc x n check false` by any `n ≤ LEAN_RC_INC_MAX` in front of a body with the
closure simulation at `[OtherHeaders]` and headroom 0 has the closure simulation at
`[OtherHeaders]` and headroom 0, at every fact. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Lean.Name → Value}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : Lean.FVarId} {count : Nat} {check : Bool}
    {fact : CertiLean.Runtime.State → Prop}
    {next : Lean.Compiler.LCNF.Code .impure}
    (small : count ≤ 0x10000)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code 0 (fun _ => True) [otherHeaders] next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code 0 fact [otherHeaders]
      (.inc objectId count check false next) :=
  ClosureCountedRecursiveWith.incZero includes checkedProgramInput header directTarget functionNames
    small (fun _ _ _ => trivial) increments nextRecursive

/-- A field projection `let y := x.i` with an object-represented destination in front of a body
with the closure simulation at `[OtherHeaders]` has the closure simulation at `[OtherHeaders]`, at
every fact. -/
example {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Lean.Name → Value} {headroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : Lean.Compiler.LCNF.LetDecl .impure} {next : Lean.Compiler.LCNF.Code .impure}
    {index : Nat} {objectId : Lean.FVarId} {fact : CertiLean.Runtime.State → Prop}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom (fun _ => True) [otherHeaders]
        next) :
    ClosureCountedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact [otherHeaders]
      (.let declaration next) :=
  ClosureCountedRecursiveWith.projectionLet certificate composites_eq functionNames compatibility
    valueShape objectType (fun _ _ _ => trivial) letAssigns nextRecursive

/-- A closure application `let x := f y₁ … yₙ` of an object type in front of a body with the
closure simulation at `[OtherHeaders]` has the closure simulation at `[OtherHeaders]`, at every
fact, from the application contract at `[OtherHeaders]`. -/
example {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Lean.Name → Value} {runtimeHeader : Program.HeaderBoundary}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure} {next : Lean.Compiler.LCNF.Code .impure}
    {closure : Lean.FVarId} {arguments : Array (Lean.Compiler.LCNF.Arg .impure)} {headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ClosureApplicationExecution.FixedResolvedTarget (clightModel program runtime) targetLocals
          temps memory LP64ClightContext.context arity header)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (bounded : arguments.size ≤ directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (applications :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure headroom
        [otherHeaders])
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom (fun _ => True) [otherHeaders]
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact [otherHeaders]
      (.let declaration next) :=
  ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq objectType notTail
    target argumentsSetup bounded argumentTypes applications resultsObjects (fun _ _ _ => trivial)
    preserves letAssigns nextRecursive

/-- The application contract at `[OtherHeaders]` holds for the saturating applications of a call
relation whose callees compute from the calling state back to it and keep the caller's locals, at
every program and every base runtime with silent external calls. -/
example {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Lean.Name → Value}
    {call : Lean.Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          finalState = state ∧
            ∃ function,
              (clightModel program base).findFunction (code name) = some (.internal function) ∧
                ClightSemantics.functionType function =
                  ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
                ∀ (allocation : BlockAllocation) (argumentValues : List Value),
                  allocation.ArgumentsRelation arguments argumentValues →
                    ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function
                        argumentValues v ∧
                      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (reads : ∀ name arguments state finalState result,
      call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId) :
    CountedApplicationsRefineWith (ClosureApplicationRuntimeLayer.extend program base) ids code
      (MatchedApplyClosure call) 0 [otherHeaders] :=
  countedApplicationsRefineWith (CalleesRunWith.of_computes quiet computes preserves) reads
    increments decrements releases

open Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC.SemanticBridge
  CertiLean.EmitC.Simulation in
/-- The counted call of every generated function whose body is certified by `ClosureCasesReadyWith`
runs from every caller memory with the counts, the closure blocks and `OtherHeaders`, from the
application contract at `[OtherHeaders]`: every law that the call asks of the further entry
premises holds at `[OtherHeaders]`. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    {code : Lean.Name → Value}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0
        [otherHeaders])
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Lean.Name}
    (codePointers :
      ∀ {f : Lean.Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {applies : Bool} {room : Nat} {closures : Bool}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ [otherHeaders], premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClosureCasesReadyWith.closureCountedCallRunToWith checkedProgramInput closed refined entries
    applications resultsObjects above callee applicationsWith preserves decrements releases erases
    frees increments letAssigns heaps baseContext_eq codePointers keep tagged shared ready entry
    fits tags apart sharedArguments sharedClosures nodup typed bound execution

open Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC.SemanticBridge
  CertiLean.EmitC.Simulation in
/-- The same with the contract at `[OtherHeaders]` derived, not assumed: at the closure
application runtime over every base runtime whose external calls have the empty trace, and closure
applications matched to a call relation whose calls keep the calling state and its locals and whose
callees, of the callee type of `lean_apply_n`, compute the result, the contract holds
(`countedApplicationsRefineWith` after `CalleesRunWith.of_computes`). -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    {code : Lean.Name → Value}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    {base : Runtime.Interface}
    {call : Lean.Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    (runtime_eq : runtime = ClosureApplicationRuntimeLayer.extend program base)
    (apply_eq : primitives.applyClosure = MatchedApplyClosure call)
    (quiet : ∀ external values memory trace returned memory',
      (clightModel program base).externalCall external values memory trace returned memory' →
        trace = (clightModel program base).emptyTrace)
    (computes :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          finalState = state ∧
            ∃ function,
              (clightModel program base).findFunction (code name) = some (.internal function) ∧
                ClightSemantics.functionType function =
                  ClosureApplicationRuntimeLayer.calleeFunctionType arguments.length ∧
                ∀ (allocation : BlockAllocation) (argumentValues : List Value),
                  allocation.ArgumentsRelation arguments argumentValues →
                    ∃ v, CertiLean.Runtime.Header.Inline.Computes program base function
                        argumentValues v ∧
                      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (reads : ∀ name arguments state finalState result,
      call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Lean.Name}
    (codePointers :
      ∀ {f : Lean.Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared : Param .impure → Bool) {applies : Bool} {room : Nat} {closures : Bool}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ [otherHeaders], premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  subst runtime_eq
  exact ClosureCasesReadyWith.closureCountedCallRunToWith checkedProgramInput closed refined entries
    applications resultsObjects above callee
    (apply_eq ▸ countedApplicationsRefineWith (CalleesRunWith.of_computes quiet computes preserves)
      reads increments decrements releases)
    preserves decrements releases erases frees increments letAssigns heaps baseContext_eq
    codePointers keep tagged shared ready entry fits tags apart sharedArguments sharedClosures nodup
    typed bound execution

open Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC.SemanticBridge
  CertiLean.EmitC.Simulation in
/-- The closure simulation of every body certified by `ClosureCasesReadyOn`, at every list
`kinded` of discriminants of any kind, at `[OtherHeaders]`: the entry premise that the `cases` on
those discriminants read is the one in the list. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    {code : Lean.Name → Value}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Lean.Name}
    (codePointers :
      ∀ {f : Lean.Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed tagged shared kinded : List Lean.FVarId} {room : Nat}
    {applies closures : Bool} {body : Code .impure}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded false [] (fun _ => none) owned borrowed room tagged shared body)
    {returnType : Lean.Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {result : CertiLean.Runtime.Value}
    {bodyState : CertiLean.Runtime.State}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0
        [otherHeaders]) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit room source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines [] owned borrowed source)
      [otherHeaders] body :=
  ClosureCasesReadyOn.closureCountedRecursiveOn checkedProgramInput closed refined entries
    applications resultsObjects baseContext_eq codePointers ready returnsReady sharedClosures
    allocated applicationsWith preserves decrements releases erases frees increments letAssigns
    (fun _ => ⟨otherHeaders, List.mem_singleton_self _, fun _ _ _ others => others⟩)
    (fun allowed => absurd allowed Bool.false_ne_true)

open Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Laws CertiLean.EmitC.SemanticBridge
  CertiLean.EmitC.Simulation in
/-- The counted call of every generated function whose body is certified by `ClosureCasesReadyOn`
at the parameters that `kinded` selects, at `[OtherHeaders]`, from the contract at
`[OtherHeaders]`: the entry premise that the `cases` on those parameters read is the one in the
list, so the call asks only that the arguments they take are tagged scalars below `2^32` or heap
values (`kinds`). -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    {code : Lean.Name → Value}
    (checkedProgramInput : program.input = certified.program)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0
        [otherHeaders])
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Lean.Name}
    (codePointers :
      ∀ {f : Lean.Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared kinded : Param .impure → Bool) {applies : Bool} {room : Nat}
    {closures : Bool}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter kinded).map Param.fvarId) false []
        (fun _ => none)
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit room state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (kinds :
      ∀ value ∈ keptArguments kinded callee.declaration.params.toList arguments,
        value.ObjectCaseTagBounded)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model { primitives with call := R })
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ [otherHeaders], premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClosureCasesReadyOn.closureCountedCallRunToOn checkedProgramInput closed refined entries
    applications resultsObjects above callee applicationsWith preserves decrements releases erases
    frees increments letAssigns heaps baseContext_eq codePointers keep tagged shared kinded ready
    (fun _ => ⟨otherHeaders, List.mem_singleton_self _, fun _ _ _ others => others⟩) entry fits
    tags kinds (fun _ _ _ _ member => nomatch member) apart sharedArguments sharedClosures nodup
    typed bound execution

open Lean.Compiler.LCNF in
/-- An object `cases` with no alternative on an owned local among `kinded` is certified with no
tagged local, at every runtime with the object-tag layer and every discriminant of object type. -/
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Lean.Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Lean.Name} {applies : Bool}
    {owned borrowed shared : List Lean.FVarId} {room : Nat} {discriminant : Lean.FVarId}
    {typeName : Lean.Name} {resultType : Lean.Expr}
    (live : discriminant ∈ owned) (layer : ObjectTagLayer program runtime)
    (discriminantObject :
      (callee.directContext.localType discriminant).any Direct.isObjectType = true) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
      applies [discriminant] false [] (fun _ => none) owned borrowed room [] shared
      (.cases (.mk typeName resultType discriminant ⟨[]⟩)) :=
  .objectCasesKinded (List.mem_singleton_self _) (.inl live) layer discriminantObject
    (fun _ member => nomatch member) (fun _ member => nomatch member)

/-- `KindedBounded` holds at a local whose value is a heap value, at every state. -/
example (state : CertiLean.Runtime.State) (x : Lean.FVarId)
    (address : CertiLean.Runtime.Address) (read : state.read x = some (.heap address)) :
    KindedBounded [x] state := by
  intro _ member value valueRead
  rcases List.mem_singleton.mp member with rfl
  rw [read] at valueRead
  cases valueRead
  exact .heap address

open Lean.Compiler.LCNF in
/-- The premise `kinds` of `ClosureCasesReadyOn.closureCountedCallRunToOn` holds at arguments that
are heap values, at every selection `kinded` of the parameters. -/
example (kinded : Param .impure → Bool) (params : List (Param .impure))
    (arguments : List CertiLean.Runtime.Value)
    (heaps : ∀ value ∈ arguments, ∃ address, value = .heap address) :
    ∀ value ∈ keptArguments kinded params arguments, value.ObjectCaseTagBounded := by
  induction params generalizing arguments with
  | nil =>
      intro value member
      obtain ⟨address, rfl⟩ := heaps value (by simpa [keptArguments] using member)
      exact .heap address
  | cons param params ih =>
      cases arguments with
      | nil => intro value member; simp [keptArguments] at member
      | cons argument arguments =>
          have rest := ih arguments fun value member => heaps value (List.mem_cons_of_mem _ member)
          intro value member
          simp only [keptArguments] at member
          split at member
          · rcases List.mem_cons.mp member with rfl | member
            · obtain ⟨address, rfl⟩ := heaps _ (List.mem_cons.mpr (.inl rfl))
              exact .heap address
            · exact rest value member
          · exact rest value member

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms ClosureCasesReadyOn.closureCountedRecursiveOn
  ClosureCasesReadyWith.closureCountedRecursiveWith ObjectHeaderDiscriminant.of_kinded
  ClosureCasesReadyOn.closureCountedCallRunToOn ClosureCasesReadyWith.closureCountedCallRunToWith

end CertiLeanTest.Closure.HeaderPremises
