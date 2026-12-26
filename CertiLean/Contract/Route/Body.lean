/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Counted.Run
import CertiLean.Contract.Route.Apply
import CertiLean.Contract.Route.Keeps
import CertiLean.Contract.Route.Nodes
import CertiLean.Simulation.Concrete.Body.Shaped
import CertiLean.Simulation.Concrete.Cases.IfJoins
import CertiLean.Simulation.Concrete.Heap.Counted.JoinBodies
import CertiLean.Simulation.Concrete.Heap.Counted.Keeping
import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag
import CertiLean.Simulation.Concrete.Heap.Decrement.Known
import CertiLean.Simulation.Concrete.Heap.DeleteReset
import CertiLean.Simulation.Concrete.Heap.Header.Keeps
import CertiLean.Simulation.Concrete.Heap.SelectedTag

/-!
# The bodies of the counted route

One predicate for the bodies of generated functions in which reference counts, reads of closed
terms, join points, `cases`, contract calls, linked calls and closures appear together, and one
simulation for it.

* `RouteBodyReady … env code`: every node of `code` is one that the route simulates, under the join
  points `env`. A node with a certificate of the base route (`CalleeBodyReadyWith`) is taken from
  a certificate of that node before any code, so the predicate has no certificate of its own for a
  `let`, a count step or a setter.
* `RouteBodyReady.recursive`: such a body has the counted simulation to a return, from the steps of
  the single nodes (`CountedRun`), at every tie with the laws `RouteKeeps`, before every Clight
  tail, at every lexical root and under every source join environment that extends `env`.

The one source fact that the simulation carries is that of the setter check and the deletion check
(`InPlaceAt`): the object of every setter is counted, and every object that a `del` frees is a
counted constructor. What a node reads of the memory comes from the tie. A decrement
that may be final reads the kinds and the headers of the heap (`ReleasedTie`, `MpzHeaders`), a
`cases` on an object the tags of the objects that are no constructors (`OtherHeaders`), a read of a
scalar field the scalar areas of the constructor objects (`ScalarHeapReady`), and a node that builds
or applies a closure the closures of the heap (`ClosureNodes`). Nothing is asked of the counts, of
the locals or of the shape of the heap.

The application of a closure is a run of the source application of the primitives, whose calls may
run any function of the program: `ClosureNodes` has these runs as a premise.

A node outside the constructors of the predicate is not covered: `reset` and `reuse`, for example.
The callee is a `JoinedCallee`, so a join point may stand anywhere in the body.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A simulation whose second entry premise is the source fact `fact`, the types of the locals and
the source execution that it simulates is one at `fact` alone: every simulation receives a typed
source state and an execution. -/
theorem LocatedRecursiveWith.of_run
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {first : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {rest : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {fact : CertiLean.Runtime.State → Prop}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root
        (first ::
          (fun _ state _ =>
            fact state ∧ SourceStateTyped directContext state ∧
              Exec (CertiLean.Runtime.model primitives) sourceJoins state code sourceResult) ::
            rest)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root
      (first :: (fun _ state _ => fact state) :: rest) := by
  have strengthen : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State},
      (∀ premise ∈ first :: (fun _ state _ => fact state) :: rest,
        premise allocation state memory) →
      SourceStateTyped directContext state →
      Exec (CertiLean.Runtime.model primitives) sourceJoins state code sourceResult →
      ∀ premise ∈ first ::
          (fun _ state _ =>
            fact state ∧ SourceStateTyped directContext state ∧
              Exec (CertiLean.Runtime.model primitives) sourceJoins state code sourceResult) ::
            rest,
        premise allocation state memory := by
    intro allocation state memory held typed execution premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ List.mem_cons_self
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨held _ (List.mem_cons_of_mem _ List.mem_cons_self), typed, execution⟩
    · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed extends_ execution =>
      withEntryPremises_iff.mp (recursive located) (strengthen held typed execution) typed
        extends_ execution
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed invariantHeld extends_ execution =>
      withEntryPremises_iff.mp (recursive located) (strengthen held typed execution) typed
        invariantHeld extends_ execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed extends_ preserved execution =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
        (strengthen held typed execution) typed extends_ preserved execution
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed invariantHeld extends_ preserved execution =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
        (strengthen held typed execution) typed invariantHeld extends_ preserved execution

/-- In a source execution of a `cases` on a local of object type, whose arms all name constructors
of an index below `2 ^ 32` or over primitives that read only tags below `2 ^ 32`
(`Primitives.smallTags`), the value of the local is a tagged scalar below `2 ^ 32` or a heap object:
the types exclude an unboxed scalar, and the tag selects an arm. -/
theorem ObjectHeaderDiscriminant.of_cases {directContext : Direct.Context}
    {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    {state : CertiLean.Runtime.State} {typeName : Name} {resultType : Expr}
    {discriminant : FVarId} {discriminantType : Expr} {alternatives : List (Alt .impure)}
    {result : ExecResult (CertiLean.Runtime.model primitives)} {value : CertiLean.Runtime.Value}
    (lookup : directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (bounded : constructorArms alternatives = true ∨ primitives.smallTags = true)
    (typed : SourceStateTyped directContext state)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) result)
    (read : state.read discriminant = some value) : ObjectHeaderDiscriminant state value := by
  obtain ⟨found, tag, body, foundRead, modelTag, selection, _⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  obtain rfl : found = value := Option.some.inj (foundRead.symm.trans read)
  have small : tag < 2 ^ 32 := bounded.elim
    (fun constructors => selectAlt?_lt_of_constructorArms constructors selection)
    fun on => CertiLean.Runtime.Value.lt_of_readTag? on modelTag
  have tagRead := CertiLean.Runtime.Value.caseTag?_of_readTag? modelTag
  obtain ⟨type, typeLookup, valueTyped⟩ := typed read
  obtain rfl := Option.some.inj (typeLookup.symm.trans lookup)
  cases valueTyped with
  | tagged payload =>
      cases tagRead
      exact .tagged _ small
  | heap address =>
      cases found : state.heap address with
      | none => simp [CertiLean.Runtime.Value.caseTag?, found] at tagRead
      | some object => exact .heap address object found
  | scalar scalar =>
      rw [CertiLean.Runtime.Scalar.isObjectType_impureType] at objectType
      cases objectType

/-- In a source execution of a `cases` on a local of object type whose arms all name constructors
of an index below `2 ^ 32`, the value of the local is a tagged scalar below `2 ^ 32` or a heap
object: the types exclude an unboxed scalar, and the tag selects an arm. It is the case of
`ObjectHeaderDiscriminant.of_cases` that needs no bound on the tags. -/
theorem ObjectHeaderDiscriminant.of_constructorArms {directContext : Direct.Context}
    {primitives : CertiLean.Runtime.Primitives} {joins : JoinEnv}
    {state : CertiLean.Runtime.State} {typeName : Name} {resultType : Expr}
    {discriminant : FVarId} {discriminantType : Expr} {alternatives : List (Alt .impure)}
    {result : ExecResult (CertiLean.Runtime.model primitives)} {value : CertiLean.Runtime.Value}
    (lookup : directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (constructors : constructorArms alternatives = true)
    (typed : SourceStateTyped directContext state)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) result)
    (read : state.read discriminant = some value) : ObjectHeaderDiscriminant state value :=
  .of_cases lookup objectType (.inl constructors) typed execution read

/--
`RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers cells
tails joins drops tags scalars closures excluded checked env code`: every node of the body `code` of
the generated function `callee` of the module `P` is one that the counted route simulates, where
`env` binds the join points in scope. `pointers` and `cells` are the closed terms that a `let` may
read and `functions` the C functions of the calls, as in `CalleeBodyReadyWith`; `checked` are the
declarations whose calls the module proves itself and `excluded` the names that no call may have
(`ContractLine.checkValue`).

* `return`, `unreachable`: `return x` and `unreach type`;
* `tail`: at `tails = true`, a self tail call;
* `filled`: a reference constructor followed by setters of its own scalar fields, covering every
  full word before any other operation;
* `letStep`: a `let` that has a certificate of the base route before some code `rest`, whose value
  passes `ContractLine.checkValue` and that is no self tail call: an erased value, a literal, a
  constructor, an object projection, a boxing to a tagged pointer, a read of a closed term, and a
  call of a function of the module, a linked function or a runtime contract. At `scalars = true` a
  constructor has no `size_t` field and fewer than eight scalar bytes (`small`);
* `boxedCall`: an ordinary call with the certified header for erased arguments;
* `memberCall`: an ordinary call of a function of the module that is no tail call. C has no argument
  for a void parameter of it. The function may be the caller itself, which `letStep` excludes;
* `persistentInc`, `inc`, `dec`: an increment, and at `drops = true` a decrement of one reference;
* `decKnown`: at `drops = true`, a decrement of one reference to an object with `objects` object
  fields, `lean_dec_ref_known`;
* `isShared`: the exclusiveness test `let c := isShared x`;
* `box`, `unbox`: a boxing `let y := box x` of a value of any of the seven boxed types, and the read
  `let y := unbox x` of a boxed `UInt8`, `UInt16` or `UInt32`;
* `unboxObject`: a read of a heap box through the scalar heap relation and the unbox contracts;
* `wordLiteral`: a natural literal `n`, `2 ^ 32 ≤ n < 2 ^ 63`, the call `lean_uint64_to_nat`, in a
  program that has this inline function of the header;
* `scalarProjection`, `usizeProjection`: at `scalars = true`, the read of a scalar or a `size_t`
  field of a constructor object;
* `pap`: at `closures = true`, a partial application `let y := pap f xs` that has a certificate of
  the base route, `lean_alloc_closure` and one `lean_closure_set` for each argument;
* `apply`: at `closures = true`, an application `let y := g xs` of a closure `g` to between one and
  `closureMaxArgs` arguments, `lean_apply_n`;
* `objectSet`: a store into an object field of a constructor object;
* `persistentDec`: a decrement of a persistent object, for which the emitter prints nothing;
* `setTag`, `scalarSet`, `usizeSet`: an update of the tag of a constructor object, and a store into
  a scalar or a `size_t` field of one;
* `delete`: a deletion `del x`, `lean_del_object`;
* `jp`, `jmp`: at `joins = true`, a join point with a new name, whose body may jump to the older
  ones only, and a jump to one in scope;
* `scalarIf`, `scalarSwitch`: a `cases` on a `UInt8` that the emitter lowers to an `if` or to a
  `switch`;
* `objectCases`: at `tags = true`, a `cases` on a local of object type, lowered to a C `if` or
  `switch` on `lean_obj_tag`. Its arms all name constructors, or the primitives read only tags below
  `2 ^ 32` (`Primitives.smallTags`): at a default arm nothing else bounds the tag.
-/
inductive RouteBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : JoinedCallee program runtime)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (tails joins drops tags scalars closures : Bool)
    (excluded : List Name)
    (checked : List (Decl .impure)) :
    JoinEnv → Code .impure → Prop where
  | return {env : JoinEnv} (fvarId : FVarId) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.return fvarId)
  | unreachable {env : JoinEnv} (type : Expr) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.unreach type)
  | tail {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : tails = true)
      (site :
        Nonempty (SelfTailSite callee.directContext declaration next) ∧
            Nonempty
              (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
                runtimeHeader) ∨
          Nonempty (SelfTailBufferedSite callee.directContext declaration next)) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | orderedTail {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : tails = true)
      (site : OrderedTail callee.directContext declaration next)
      (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | filled {env : JoinEnv} {declaration : LetDecl .impure} {rest next : Code .impure}
      {info : CtorInfo} {args : Array (Arg .impure)}
      (ctor : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (header : Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (setters : ScalarSetters program runtimeHeader)
      (little : primitives.byteOrder = .little)
      (shape : declaration.value = .ctor info args)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (chain : FillChain declaration.fvarId info next (.initial info.ssize) rest)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration rest)
  | letStep {env : JoinEnv} {declaration : LetDecl .impure} {rest next : Code .impure}
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.let declaration rest))
      (restNotTail : Direct.isTailCall callee.directContext (.let declaration rest) = false)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (value : ContractLine.checkValue excluded checked declaration.value = true)
      (small :
        scalars = true → ∀ ⦃info : CtorInfo⦄ ⦃arguments : Array (Arg .impure)⦄,
          declaration.value = .ctor info arguments → info.usize = 0 ∧ info.ssize < 8)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | boxedCall {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (call : CallLet program callee.directContext callee.lowered.function functions declaration)
      (header : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList = true)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (value : ContractLine.checkValue excluded checked declaration.value = true)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | memberCall {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      (call : OrdinaryCallLet program callee.directContext callee.lowered.function declaration)
      {function : Clight.Function} (found : functions call.name = some function)
      (internal : call.fundef = .internal function)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList = true)
      (variables :
        ∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList, argument ≠ .erased)
      (declared : ∃ d ∈ P, d.name = call.name)
      (mask :
        ∀ d ∈ P, d.name = call.name →
          d.params.toList.map (fun parameter => parameter.type.isVoid) =
            call.parameters.map fun parameter => parameter.type.isVoid)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (value : ContractLine.checkValue excluded checked declaration.value = true)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | persistentInc {env : JoinEnv} {objectId : FVarId} {count : Nat} {check : Bool}
      {next : Code .impure}
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.inc objectId count check true next)
  | inc {env : JoinEnv} {objectId : FVarId} {count : Nat} {check : Bool}
      {rest next : Code .impure}
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.inc objectId count check false rest))
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.inc objectId count check false next)
  | dec {env : JoinEnv} {objectId : FVarId} {check : Bool} {rest next : Code .impure}
      (allowed : drops = true)
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.dec objectId 1 check false none rest))
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.dec objectId 1 check false none next)
  | decKnown {env : JoinEnv} {objectId : FVarId} {check : Bool} {objects : Nat}
      {next : Code .impure}
      (allowed : drops = true)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (fit : objects < 2 ^ 32)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.dec objectId 1 check false (some objects) next)
  | isShared {env : JoinEnv} {declaration : LetDecl .impure} {rest next : Code .impure}
      {objectId : FVarId}
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.let declaration rest))
      (shared : declaration.value = .isShared objectId)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | box {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure} {sourceType : Expr}
      {valueId : FVarId}
      (includes : ScalarBoxingRuntimeLayer.Includes runtime)
      (header :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader type)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .box sourceType valueId)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | unbox {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      {surface : Surface.CType} {destinationType : Clight.CType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (scalar : ScalarUnbox declaration.type surface destinationType)
      (valueShape : declaration.value = .unbox valueId)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | unboxObject {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      {valueId : FVarId} {type : Correspondence.ScalarBoxingType} {ghost : MpzGhost}
      (allowed : scalars = true)
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (members : UnboxMembers program)
      (includes : ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (object : taggedBoxType? type.expr = false)
      (valueShape : declaration.value = .unbox valueId)
      (typed : declaration.type = type.expr)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | wordLiteral {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure} {value : Nat}
      (boundary : WordProgramBoundary program)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat value))
      (notSmall : ¬ value < UInt32.size)
      (small : value < 2 ^ 63)
      (object : Direct.isObjectType declaration.type = true)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | scalarProjection {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      {wordIndex offset : Nat} {objectId : FVarId} {fieldType : Correspondence.ScalarFieldType}
      (allowed : scalars = true)
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | usizeProjection {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure}
      {index : Nat} {objectId : FVarId}
      (allowed : scalars = true)
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (valueShape : declaration.value = .uproj index objectId)
      (typed : Correspondence.SupportedType.usize.expr = declaration.type)
      (bound : index < 2 ^ 31)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | pap {env : JoinEnv} {declaration : LetDecl .impure} {rest next : Code .impure}
      {functionName : Name} {arguments : Array (Arg .impure)}
      (allowed : closures = true)
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.let declaration rest))
      (valueShape : declaration.value = .pap functionName arguments)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | apply {env : JoinEnv} {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
      {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
      (allowed : closures = true)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (valueShape : declaration.value = .fvar closure arguments)
      (size_eq : arguments.size = arity.value)
      (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
      (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
      (argumentTypes :
        CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
          (List.replicate (arity.value + 1)
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
      (erasedBox :
        Arg.erased ∈ arguments.toList →
          Nonempty
            (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.let declaration next)
  | objectSet {env : JoinEnv} {objectId : FVarId} {index : Nat} {value : Arg .impure}
      {rest next : Code .impure}
      (node :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails drops (.oset objectId index value rest))
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.oset objectId index value next)
  | persistentDec {env : JoinEnv} {objectId : FVarId} {count : Nat} {check : Bool}
      {objects : Option Nat} {next : Code .impure}
      (refinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.dec objectId count check true objects next)
  | setTag {env : JoinEnv} {objectId : FVarId} {tag : Nat} {next : Code .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (header :
        SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.setTag objectId tag next)
  | scalarSet {env : JoinEnv} {objectId valueId : FVarId} {wordIndex offset : Nat} {type : Expr}
      {next : Code .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (aligned :
        Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.sset objectId wordIndex offset valueId type next)
  | usizeSet {env : JoinEnv} {objectId valueId : FVarId} {index : Nat} {next : Code .impure}
      (includes : ScalarSetRuntimeLayer.Includes runtime program)
      (setters : ScalarSetters program runtimeHeader)
      (fit : index < UInt32.size)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.uset objectId index valueId next)
  | delete {env : JoinEnv} {objectId : FVarId} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (refinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.del objectId next)
  | jp {env : JoinEnv} {declaration : FunDecl .impure} {next : Code .impure}
      (allowed : joins = true)
      (fresh : env declaration.fvarId = none)
      (body :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked env
          declaration.value)
      (nextReady :
        RouteBodyReady certified program runtime projectionIds P primitives functions callee
          pointers cells tails joins drops tags scalars closures excluded checked
          (env.insert declaration) next) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.jp declaration next)
  | jmp {env : JoinEnv} {target : FVarId} {declaration : FunDecl .impure}
      (arguments : Array (Arg .impure))
      (allowed : joins = true)
      (header :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (declared : env target = some declaration) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env (.jmp target arguments)
  | scalarIf {env : JoinEnv} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          RouteBodyReady certified program runtime projectionIds P primitives functions callee
            pointers cells tails joins drops tags scalars closures excluded checked env
            alternative.getCode) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarSwitch {env : JoinEnv} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (lookup : callee.directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          RouteBodyReady certified program runtime projectionIds P primitives functions callee
            pointers cells tails joins drops tags scalars closures excluded checked env
            alternative.getCode) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | objectCases {env : JoinEnv} {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (allowed : tags = true)
      (layer : ObjectTagLayer program runtime)
      (lookup : callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (bounded : constructorArms alternatives = true ∨ primitives.smallTags = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          RouteBodyReady certified program runtime projectionIds P primitives functions callee
            pointers cells tails joins drops tags scalars closures excluded checked env
            alternative.getCode) :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/-- **A body of the counted route is one over other primitives** when the certificate of each of its
nodes over `primitives` is one over `other` (`node`), and `other` differs from `primitives` in its
calls and its applications of closures only (`same`). -/
theorem RouteBodyReady.map
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives other : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins drops tags scalars closures : Bool}
    {excluded : List Name}
    {checked : List (Decl .impure)}
    (node :
      ∀ ⦃code : Code .impure⦄,
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
            true pointers cells tails drops code →
          CalleeBodyReadyWith certified program runtime projectionIds P other functions callee
            true pointers cells tails drops code)
    (same : other = { primitives with call := other.call, applyClosure := other.applyClosure })
    {env : JoinEnv} {code : Code .impure}
    (ready :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env code) :
    RouteBodyReady certified program runtime projectionIds P other functions callee pointers cells
      tails joins drops tags scalars closures excluded checked env code := by
  have refinement (steps : CertiLean.Runtime.DecrementRefinement primitives) :
      CertiLean.Runtime.DecrementRefinement other := by
    rw [same]
    exact ⟨steps.decrement, steps.delete⟩
  have boxed (steps : CertiLean.Runtime.BoxingRefinement primitives) :
      CertiLean.Runtime.BoxingRefinement other := by
    rw [same]
    exact ⟨steps.box, steps.unbox⟩
  have literal
      (steps : CertiLean.Runtime.LiteralRefinement primitives
        CertiLean.RuntimeLimits.lean64) :
      CertiLean.Runtime.LiteralRefinement other CertiLean.RuntimeLimits.lean64 := by
    rw [same]
    exact steps
  have small (on : primitives.smallTags = true) : other.smallTags = true := by
    rw [same]
    exact on
  have order (little : primitives.byteOrder = .little) : other.byteOrder = .little := by
    rw [same]
    exact little
  induction ready with
  | «return» fvarId => exact .return fvarId
  | unreachable type => exact .unreachable type
  | tail allowed site => exact .tail allowed site
  | orderedTail allowed site header => exact .orderedTail allowed site header
  | filled ctor header includes setters little shape reference chain _ next =>
      exact .filled ctor header includes setters (order little) shape reference chain next
  | letStep ready restNotTail notTail value small _ next =>
      exact .letStep (node ready) restNotTail notTail value small next
  | boxedCall call header notTail params result value _ next =>
      exact .boxedCall call header notTail params result value next
  | memberCall call found internal notTail params variables declared mask result value _ next =>
      exact .memberCall call found internal notTail params variables declared mask result value next
  | persistentInc _ next => exact .persistentInc next
  | inc ready _ next => exact .inc (node ready) next
  | dec allowed ready _ next => exact .dec allowed (node ready) next
  | decKnown allowed includes header decrement fit _ next =>
      exact .decKnown allowed includes header (refinement decrement) fit next
  | isShared ready shared _ next => exact .isShared (node ready) shared next
  | box includes header boxing littleEndian valueShape _ next =>
      exact .box includes header (boxed boxing) (order littleEndian) valueShape next
  | unbox projectionIds_eq certificate boxing scalar valueShape _ next =>
      exact .unbox projectionIds_eq certificate (boxed boxing) scalar valueShape next
  | unboxObject allowed ids cert members includes boxing little object shape typed _ next =>
      exact .unboxObject allowed ids cert members includes (boxed boxing) (order little)
        object shape typed next
  | wordLiteral boundary literals valueShape notSmall small object _ next =>
      exact .wordLiteral boundary (literal literals) valueShape notSmall small object next
  | scalarProjection allowed projectionIds_eq certificate composites_eq getters littleEndian
      valueShape typed aligned fit _ next =>
      exact .scalarProjection allowed projectionIds_eq certificate composites_eq getters
        (order littleEndian) valueShape typed aligned fit next
  | usizeProjection allowed projectionIds_eq certificate composites_eq getters valueShape typed
      bound _ next =>
      exact .usizeProjection allowed projectionIds_eq certificate composites_eq getters valueShape
        typed bound next
  | pap allowed ready valueShape _ next => exact .pap allowed (node ready) valueShape next
  | apply allowed header valueShape size_eq objectType bounded argumentTypes erasedBox _ next =>
      exact .apply allowed header valueShape size_eq objectType bounded argumentTypes erasedBox next
  | objectSet ready _ next => exact .objectSet (node ready) next
  | persistentDec decrement _ next => exact .persistentDec (refinement decrement) next
  | setTag includes header _ next => exact .setTag includes header next
  | scalarSet includes setters littleEndian fit aligned _ next =>
      exact .scalarSet includes setters (order littleEndian) fit aligned next
  | usizeSet includes setters fit _ next => exact .usizeSet includes setters fit next
  | delete includes header decrement _ next =>
      exact .delete includes header (refinement decrement) next
  | jp allowed fresh _ _ body next => exact .jp allowed fresh body next
  | jmp arguments allowed header declared => exact .jmp arguments allowed header declared
  | scalarIf discriminantType route _ arms => exact .scalarIf discriminantType route arms
  | scalarSwitch lookup uint8 route _ arms => exact .scalarSwitch lookup uint8 route arms
  | objectCases allowed layer lookup objectType bounded _ arms =>
      exact .objectCases allowed layer lookup objectType (bounded.imp_right small) arms

/-- The certificate of an exclusiveness test `let c := isShared x`: the `lean_is_exclusive` chain of
the header, the layout of its object composite and the type of the result. Every other certificate
of a `let` is for another value. -/
theorem CalleeBodyReadyWith.isShared_inv
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails drops : Bool}
    {declaration : LetDecl .impure} {next : Code .impure} {objectId : FVarId}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops (.let declaration next))
    (shared : declaration.value = .isShared objectId) :
    ∃ ids : DataRuntimeHeaderClight.Identifiers,
      projectionIds = ids.release.projection ∧
        Nonempty
          (DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
            runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids)) ∧
        program.composites ids.release.projection.objectComposite =
          some ids.release.projection.objectLayout ∧
        declaration.type = ImpureType.uint8 := by
  cases ready
  case isShared ids projectionIds_eq exclusive objectLayout _ _ declarationType _ =>
    exact ⟨ids, projectionIds_eq, ⟨exclusive⟩, objectLayout, declarationType⟩
  all_goals exfalso
  all_goals first
    | exact nomatch shared.symm.trans (‹CallLet _ _ _ _ _› : CallLet ..).value_eq
    | exact nomatch shared.symm.trans (‹ExternCallLet _ _ _ _ _› : ExternCallLet ..).value_eq
    | exact nomatch shared.symm.trans
        (‹ErasedExternCallLet _ _ _ _› : ErasedExternCallLet ..).value_eq
    | exact nomatch shared.symm.trans (‹OrdinaryCallLet _ _ _ _› : OrdinaryCallLet ..).value_eq
    | exact nomatch shared.symm.trans (‹SelfTailSite _ _ _› : SelfTailSite ..).value_eq
    | exact nomatch shared.symm.trans (‹OrderedTail _ _ _› : OrderedTail ..).value_eq
    | exact nomatch shared.symm.trans
        (‹SelfTailBufferedSite _ _ _› : SelfTailBufferedSite ..).value_eq
    | (simp_all; done)

theorem FillChain.returns {x info next mask code ctx ty}
    (chain : FillChain x info next mask code)
    (ready : ReturnTypeReadiness.CodeReady ctx ty code) :
    ReturnTypeReadiness.CodeReady ctx ty next := by
  induction chain with
  | done => exact ready
  | scalar _ _ _ ih | usize _ _ ih => apply ih; cases ready; assumption

/-! A checked change of the memory premise before a terminal group of calls. -/

namespace RouteSuffix

/-- Switch before the first full application. A suffix may use only the external calls
that the second run justifies. -/
def enters : LetValue .impure → Bool
  | .fap .. => true
  | _ => false

/-- Calls of closures require the entry tie. A switch with a live join point could
jump back to a decrement or another node that requires that tie. -/
def accepts (late under : Bool) : LetValue .impure → Bool
  | .fap .. => late || !under
  | .pap .. => false
  | .fvar .. => !late
  | _ => true

mutual

/-- No partial applications. All decrements and applications of a closure precede the
first full application on each path. A join point's body is checked under its defining
environment. The continuation may jump to it but cannot change its tie in doing so. -/
def check (late under : Bool) : Code .impure → Bool
  | .let d next => accepts late under d.value && check (late || enters d.value) under next
  | .dec _ _ _ _ _ next => !late && check late under next
  | .jp (.mk _ _ _ _ body) next => check late under body && check late true next
  | .inc _ _ _ _ next | .oset _ _ _ next | .uset _ _ _ next
  | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => check late under next
  | .cases (.mk _ _ _ ⟨arms⟩) => checkList late under arms
  | _ => true

/-- Check all case arms with the same incoming tie. -/
def checkList (late under : Bool) : List (Alt .impure) → Bool
  | [] => true
  | arm :: rest => checkArm late under arm && checkList late under rest

/-- Check an alternative's code. -/
def checkArm (late under : Bool) : Alt .impure → Bool
  | .alt _ _ code _ | .ctorAlt _ code _ | .default code => check late under code

end

variable {split late under : Bool} {d : LetDecl .impure} {next : Code .impure}

/-- A uniform run needs no cut. With a cut the check determines which run is available. -/
def Safe (split late under : Bool) (code : Code .impure) : Prop :=
  split = true → check late under code = true

private theorem andOf {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

/-- Each arm inherits the check independently of the other arms. -/
theorem Safe.arm {arms : List (Alt .impure)} {name ty discr}
    (safe : Safe split late under (.cases (.mk name ty discr ⟨arms⟩))) {arm : Alt .impure}
    (member : arm ∈ arms) : Safe split late under arm.getCode := by
  intro on
  have checked : checkList late under arms = true := safe on
  clear safe
  induction arms with
  | nil => exact nomatch member
  | cons a arms ih =>
    obtain ⟨first, rest⟩ := andOf checked
    rcases List.mem_cons.mp member with rfl | member
    · cases arm <;> exact first
    · exact ih member rest

/-- Non-call lets keep the phase unchanged. -/
theorem Safe.letNext (safe : Safe split late under (.let d next))
    (same : enters d.value = false) : Safe split late under next := by
  intro on
  have after := (andOf (safe on)).2
  simpa only [same, Bool.or_false] using after

/-- The field stores of a constructor cannot change the phase. -/
theorem Safe.filled {x info mask code} (chain : FillChain x info next mask code)
    (safe : Safe split late under code) : Safe split late under next := by
  induction chain with
  | done => exact safe
  | scalar _ _ _ ih | usize _ _ ih => exact ih safe

/-- Only a full application can read the list of excluded externs. -/
theorem checkValue {v : LetValue .impure} {before excluded checked}
    (noncall : enters v = false) (value : ContractLine.checkValue excluded checked v = true) :
    ContractLine.checkValue before checked v = true := by
  cases v <;> first | exact value | contradiction | skip
  case lit v => cases v <;> exact value

/-- A simulation valid from the weaker tie is valid from the stronger one. -/
theorem weaken
    {reserved rootMemory returnType invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root}
    {strong weak : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (forget : ∀ ⦃a s m⦄, strong a s m → weak a s m)
    (run : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      [WithCounts 0 weak]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      [WithCounts 0 strong] := by
  intro valid avoids below unreserved _ _ _ _ _ located
  refine withEntryPremises_iff.mpr fun held =>
    withEntryPremises_iff.mp (run valid avoids below unreserved located) ?_
  intro premise found
  rcases List.mem_singleton.mp found with rfl
  have tied := held _ List.mem_cons_self
  exact ⟨tied.1, forget tied.2⟩

/-- Before the switch, a call either has the current contract or starts the suffix
under an empty join environment. Only the latter forgets the release premise. -/
theorem Safe.step {before excluded checked}
    (uniform : split = false → before = excluded)
    (safe : Safe split late under (.let d next))
    (value : ContractLine.checkValue excluded checked d.value = true) :
    (ContractLine.checkValue (if late then excluded else before) checked d.value = true ∧
      Safe split late under next) ∨
    (late = false ∧ split = true ∧ under = false ∧ Safe split true under next) := by
  cases on : split with
  | false =>
    exact .inl ⟨by simp [uniform on, value], nofun⟩
  | true =>
    obtain ⟨allowed, after⟩ := andOf (safe on)
    cases late with
    | true => exact .inl ⟨value, fun _ => after⟩
    | false =>
      cases call : enters d.value with
      | false => exact .inl ⟨checkValue call value, on ▸ safe.letNext call⟩
      | true =>
        have top : under = false := by
          cases eq : d.value <;> rw [eq] at call allowed <;> try contradiction
          simpa [accepts] using allowed
        exact .inr ⟨rfl, rfl, top, fun _ => by simpa only [call, Bool.false_or] using after⟩

/-- A node excluded in the suffix still has the entry tie. -/
theorem Safe.early (active : late = true → split = true)
    (safe : Safe split late under (.let d next))
    (shape : ∀ flag, accepts true flag d.value = false) : late = false := by
  cases late with
  | false => rfl
  | true => exact absurd ((andOf (safe (active rfl))).1.symm.trans (shape under)) (by decide)

/-- Every decrement has the release facts, including a known-size decrement. -/
theorem Safe.dec {x n c p k} (active : late = true → split = true)
    (safe : Safe split late under (.dec x n c p k next)) :
    late = false ∧ Safe split late under next := by
  refine ⟨?_, fun on => (andOf (safe on)).2⟩
  cases late with
  | false => rfl
  | true => exact absurd (andOf (safe (active rfl))).1 Bool.false_ne_true

/-- Check the join body at its definition and protect its incoming jumps. -/
theorem Safe.join {decl : FunDecl .impure} (safe : Safe split late under (.jp decl next)) :
    Safe split late under decl.value ∧ Safe split late true next := by
  cases decl
  exact ⟨fun on => (andOf (safe on)).1, fun on => (andOf (safe on)).2⟩

end RouteSuffix

/-- **Counted simulation with distinct entry and result ties.** In a split run a full
application can discard the release part of the tie. The body passes `RouteSuffix.check`
so a switch cannot jump back to a join requiring the earlier tie. Every closure call and
every decrement uses the original tie. Each run supplies its own checked table exclusions.
A path returning without a switch uses `forget` at the return. The ordinary simulation
below specializes both ties to the same predicate and needs no extra syntax check. -/
theorem RouteBodyReady.recursivePhased {fieldReads : Bool} {gives : Source.Model.ForeignAnswers}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {ties : Bool → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins drops tags scalars closures : Bool}
    {excluded : List Name}
    {checked : List (Decl .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {staticValue cellValue : Name → SourceValue}
    {split : Bool} {before : List Name}
    (uniform : split = false → before = excluded)
    (forget : ∀ ⦃a s m⦄, ties false a s m → ties true a s m)
    (run : ∀ late : Bool,
      CountedRun gives certified program runtime projectionIds P primitives functions callee R
        (ties late) (fun _ _ _ => True) within pointers cells checked reserved rootMemory returnType
        targetLocals rootAllocation staticValue cellValue (if late then excluded else before))
    {codes : Name → Value}
    (keeps : ∀ late : Bool, KeepsRouteStep scalars projectionIds codes (ties late))
    (keepsInPlace : CertiLean.Runtime.Primitives.KeepsInPlace { primitives with call := R })
    (released :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, ties false allocation state memory →
          ReleasedTie allocation state memory)
    (bigHeaders :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, ties false allocation state memory →
          MpzHeaders allocation state memory)
    (others : ∀ late : Bool,
      tags = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, ties late allocation state memory →
          OtherHeaders allocation.embedding state.heap memory)
    (scalarHeap : ∀ late : Bool,
      scalars = true → ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, ties late allocation state memory →
          ScalarHeapReady allocation state memory)
    (closureNodes :
      closures = true →
        ClosureNodes program runtime projectionIds callee.directContext codes
          primitives.applyClosure 0 (ties false) within)
    (allocated :
      tags = true →
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
          callee.lowered.function targetLocals)
    {functionContinuation callContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot}
    (structural :
      joins = true →
        JumpStructuralEnvironment program runtime projectionIds callee.directContext
          callee.lowered functionContinuation root)
    (restarts : ∀ late : Bool,
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (argumentArray : Array (Arg .impure)) (resultId : FVarId),
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 (ties late)]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 (ties true)) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)))
    {result : CertiLean.Runtime.Value} {bodyState : CertiLean.Runtime.State}
    {env : JoinEnv} {code : Code .impure}
    (ready :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env code)
    {late under : Bool}
    (active : late = true → split = true)
    (scope : under = false → env = JoinEnv.empty)
    (safe : RouteSuffix.Safe split late under code)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (same : executionContinuation.callContinuation = callContinuation)
    (bodies :
      JoinBodies program runtime { primitives with call := R } projectionIds
        callee.directContext callee.lowered functionContinuation callContinuation targetLocals
        rootAllocation reserved rootMemory
        (fun sourceJoins declaration =>
          [CountsReady 0,
            fun _ state _ =>
              CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state declaration.value,
            ties late])
        (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
          (ResultRelationAt (WithCounts 0 (ties true)) program runtime { primitives with call := R }
            projectionIds callContinuation targetLocals rootAllocation))
        (.returned result bodyState) env root)
    {sourceJoins : JoinEnv} (grows : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state code) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 (ties true)) program runtime { primitives with call := R }
          projectionIds callContinuation targetLocals rootAllocation))
      code clightTail root [WithCounts 0 (ties late)] := by
  have environment :
      ErasedLetProgramEnvironment certified program runtime callee.declaration
        callee.directContext callee.lowered.function :=
    ⟨(run false).programInput, (run false).directContext_eq, callee.functionNames⟩
  induction ready generalizing late under executionContinuation sourceJoins clightTail with
  | «return» fvarId =>
      subst same
      have finish : ∀ ⦃a s m⦄, ties late a s m → ties true a s m := by
        cases late
        · exact forget
        · exact fun _ _ _ held => held
      refine RouteSuffix.weaken finish ?_
      exact LocatedRecursiveWith.returnLocal_at (fvarId := fvarId)
        (fun _ _ _ _ relation freedEquation tied =>
          (run true).keeps.freeListCounts tied relation
            (fun _ member => localBlock_of_mem_blocksOfLocals member) freedEquation)
        returnsReady.returned
  | unreachable type =>
      exact LocatedRecursiveWith.intro_entryPremise fun _ _ _ _ _ _ _ execution =>
        nomatch (Exec.unreachable_iff _ _ _ _ _).mp execution
  | tail allowed site =>
      subst same
      rcases site with ⟨⟨site⟩, ⟨header⟩⟩ | ⟨⟨site⟩⟩
      · exact callee.selfTailLetWith (run late).programInput (run late).baseContext_eq site header
          (restarts late allowed _ _ _)
      · exact callee.selfTailBufferedLetWith site (restarts late allowed _ _ _)
  | orderedTail allowed site header =>
      subst same
      exact callee.selfTailLetWithOrdered (run late).programInput (run late).baseContext_eq site header
        (restarts late allowed _ _ _)
  | filled ctor header includes setters little shape reference chain _ nextRecursive =>
      refine RouteStep.filledWith (primitives := { primitives with call := R })
        environment includes (keeps late) ctor header setters little shape reference chain keepsInPlace
        (by decide) (nextRecursive active scope (RouteSuffix.Safe.filled chain
          (safe.letNext (by rw [shape]; rfl))) ?_ same bodies grows)
      exact chain.returns returnsReady.letDecl_next
  | letStep node restNotTail notTail value small _ nextRecursive =>
      rcases safe.step uniform value with ⟨localValue, safeNext⟩ | ⟨rfl, on, top, safeNext⟩
      · refine (run late).letStep node restNotTail notTail localValue ?_
          (fun _ _ shape => (keeps late).keepsConstructor fun on => small on shape)
          (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
      · obtain rfl := scope top
        refine RouteSuffix.weaken forget ((run true).letStep node restNotTail notTail value ?_
          (fun _ _ shape => (keeps true).keepsConstructor fun on => small on shape)
          (nextRecursive (fun _ => on) scope safeNext returnsReady.letDecl_next same
            JoinBodies.empty grows))
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
  | boxedCall call header notTail params result value _ nextRecursive =>
      rcases safe.step uniform value with ⟨_, safeNext⟩ | ⟨rfl, on, top, safeNext⟩
      · refine (run late).callStep call notTail params result (.inr ⟨header⟩) ?_
          (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
      · obtain rfl := scope top
        refine RouteSuffix.weaken forget ((run true).callStep call notTail params result
          (.inr ⟨header⟩) ?_ (nextRecursive (fun _ => on) scope safeNext
            returnsReady.letDecl_next same JoinBodies.empty grows))
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
  | memberCall call found internal notTail params variables declared mask result value _
      nextRecursive =>
      rcases safe.step uniform value with ⟨localValue, safeNext⟩ | ⟨rfl, on, top, safeNext⟩
      · refine (run late).memberStep call found internal notTail params variables declared mask result
          localValue ?_
          (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
      · obtain rfl := scope top
        refine RouteSuffix.weaken forget ((run true).memberStep call found internal notTail params
          variables declared mask result value ?_ (nextRecursive (fun _ => on) scope safeNext
            returnsReady.letDecl_next same JoinBodies.empty grows))
        exact ⟨fun _ _ _ guarded evaluation =>
          CertiLean.Runtime.InPlaceAtWith.letStep guarded keepsInPlace evaluation,
            fun _ _ _ _ _ _ _ => trivial⟩
  | persistentInc _ nextRecursive =>
      exact LocatedRecursiveWith.persistentInc_entryPremise
        ((nextRecursive active scope safe returnsReady.increment_next same bodies grows).mono_holds
          fun state (guarded : CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _) =>
            guarded.increment (.persistent (.tagged 0) _ _ state))
  | inc node _ nextRecursive =>
      refine (run late).incStep node ?_
        (nextRecursive active scope safe returnsReady.increment_next same bodies grows)
      exact fun _ _ _ guarded _ step => CertiLean.Runtime.InPlaceAtWith.increment guarded step
  | dec allowed node _ nextRecursive =>
      obtain ⟨rfl, safeNext⟩ := safe.dec active
      refine (run false).decStep node
        (CountedDropFrees.of_released (keeps false).decrement (keeps false).release (released allowed)
          (bigHeaders allowed) ?_ _)
        (fun _ => fun held => (released allowed held).2.1)
        (nextRecursive active scope safeNext returnsReady.decrement_next same bodies grows)
      exact fun guarded step => CertiLean.Runtime.InPlaceAtWith.decrement
        (primitives := Source.Model.prims) guarded Source.Model.prims_keepsInPlace step
  | decKnown allowed includes header decrementRefinement fit _ nextRecursive =>
      obtain ⟨rfl, safeNext⟩ := safe.dec active
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, (run false).baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedDecKnownCallFreeingRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (closures := true) (bigs := true)
          (scalars := true) (extra := ties false)
          (fact := InvariantHolds
            (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _))
          (nextFact := InvariantHolds
            (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _))
          includes ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ (run false).programInput
          header directTarget callee.functionNames fit
          (fun _ held _ => (released allowed held).1.kinds _)
          (fun guarded _ step => CertiLean.Runtime.InPlaceAtWith.decrement
            (primitives := Source.Model.prims) guarded Source.Model.prims_keepsInPlace step)
          (keeps false).decrement (keeps false).release (keeps false).erase (keeps false).free
          (keeps false).preserveTarget
          (fun _ => fun held => (released allowed held).2.2)
          (fun _ => fun held => bigHeaders allowed held)
          (fun _ => fun held => (released allowed held).2.1)
          (LocatedRecursiveWith.counted_of_withCounts
            (nextRecursive active scope safeNext returnsReady.decrement_next same bodies grows)))
  | @isShared _ declaration _ _ objectId node shared _ nextRecursive =>
      have safeNext := safe.letNext (by rw [shared]; rfl)
      obtain ⟨ids, rfl, ⟨exclusive⟩, objectLayout, declarationType⟩ := node.isShared_inv shared
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedIsSharedLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := ties late)
          (fact := InvariantHolds
            (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _))
          (nextFact := InvariantHolds
            (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _))
          (run late).programInput exclusive objectLayout (run late).namesNodup callee.functionNames shared
          declarationType
          (fun guarded read step => CertiLean.Runtime.InPlaceAtWith.letStep
            (primitives := { primitives with call := R }) guarded keepsInPlace
            (by rw [shared]; exact .isShared read step))
          (keeps late).letAssign
          (LocatedRecursiveWith.counted_of_withCounts
            (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)))
  | box includes header boxing littleEndian valueShape _ nextRecursive =>
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      exact RouteStep.boxWith (primitives := { primitives with call := R })
        environment includes header ⟨boxing.box, boxing.unbox⟩ littleEndian keepsInPlace
        (keeps late) (by decide) valueShape
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | unbox projectionIds_eq certificate boxing scalar valueShape _ nextRecursive =>
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      exact RouteStep.unboxWith (primitives := { primitives with call := R })
        projectionIds_eq certificate callee.functionNames keepsInPlace
        (keeps late) ⟨boxing.box, boxing.unbox⟩ scalar valueShape
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | unboxObject allowed ids cert members includes boxing little object shape typed _ nextRecursive =>
      have safeNext := safe.letNext (by rw [shape]; rfl)
      -- The read preserves the tie, so the continuation may read the same box again.
      exact RouteStep.unboxObjectWith (primitives := { primitives with call := R })
        ids cert callee.functionNames keepsInPlace (keeps late) members includes
        ⟨boxing.box, boxing.unbox⟩ little (scalarHeap late allowed) object shape typed
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | wordLiteral boundary literals valueShape notSmall small object _ nextRecursive =>
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      have directTarget : callee.directContext.target = LP64ClightContext.context.target := by
        rw [callee.context_eq, (run false).baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact RouteStep.wordLiteralWith (primitives := { primitives with call := R })
        environment boundary literals directTarget keepsInPlace (keeps late) valueShape
        notSmall small object
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | scalarProjection allowed projectionIds_eq certificate composites_eq getters littleEndian
      valueShape typed aligned fit _ nextRecursive =>
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      exact RouteStep.scalarProjectionWith (primitives := { primitives with call := R })
        projectionIds_eq certificate callee.functionNames keepsInPlace (keeps late) composites_eq getters
        (run late).compatibility (scalarHeap late allowed) littleEndian valueShape typed aligned fit
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | usizeProjection allowed projectionIds_eq certificate composites_eq getters valueShape typed
      bound _ nextRecursive =>
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      exact RouteStep.usizeProjectionWith (primitives := { primitives with call := R })
        projectionIds_eq certificate callee.functionNames keepsInPlace (keeps late) composites_eq getters
        (run late).compatibility (scalarHeap late allowed) valueShape typed bound
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | pap allowed node valueShape _ nextRecursive =>
      obtain rfl := safe.early active (fun _ => by rw [valueShape]; rfl)
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      obtain ⟨_, ⟨setting⟩, ⟨source⟩, arityFit, partialApply, objectResult, boxSetting⟩ :=
        node.pap_inv (run false).programInput (run false).compatibility valueShape
      exact RouteStep.papWith (primitives := { primitives with call := R })
        (closureNodes allowed) keepsInPlace (keeps false) setting source arityFit partialApply valueShape
        objectResult boxSetting (by decide)
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | apply allowed header valueShape size_eq objectType bounded argumentTypes erasedBox _
      nextRecursive =>
      obtain rfl := safe.early active (fun _ => by rw [valueShape]; rfl)
      have safeNext := safe.letNext (by rw [valueShape]; rfl)
      exact RouteStep.applyWith (primitives := { primitives with call := R })
        (closureNodes allowed) keepsInPlace (keeps false) (run false).programInput (run false).compatibility
        (run false).withinEntry header valueShape size_eq objectType bounded argumentTypes erasedBox
        (nextRecursive active scope safeNext returnsReady.letDecl_next same bodies grows)
  | @objectSet _ objectId index value _ next node _ nextRecursive =>
      have nextCounted := LocatedRecursiveWith.counted_of_withCounts (otherType := default)
        (nextRecursive active scope safe (by cases returnsReady; assumption) same bodies grows
          (clightTail := clightTail))
      cases node with
      | objectSet _ includes header =>
          cases value with
          | type _ impure => exact nomatch impure
          | erased =>
              exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
                (LocatedEntryRelation.countedErasedObjectSetRecursive (certified := certified)
                  (primitives := { primitives with call := R }) (extra := ties late)
                  (fact := InvariantHolds (some fun state =>
                    CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state
                      (.oset objectId index .erased next)))
                  includes environment header
                  (fun guarded _ step => CertiLean.Runtime.InPlaceAtWith.objectSet guarded step)
                  (fun guarded =>
                    CertiLean.Runtime.GuardedAt.counted guarded.1 fun _ _ checked => by
                      simpa [CertiLean.Runtime.setsGuarded] using checked)
                  (keeps late).preserveTarget
                  (fun _ _ _ _ _ _ _ _ held relation step _ _ _ assignment =>
                    (keeps late).objectSet relation.runtime step assignment held)
                  nextCounted)
          | fvar valueId =>
              exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
                (LocatedEntryRelation.countedObjectSetRecursive (certified := certified)
                  (primitives := { primitives with call := R }) (extra := ties late)
                  (fact := InvariantHolds (some fun state =>
                    CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state
                      (.oset objectId index (.fvar valueId) next)))
                  includes environment header
                  (fun guarded _ _ step => CertiLean.Runtime.InPlaceAtWith.objectSet guarded step)
                  (fun guarded =>
                    CertiLean.Runtime.GuardedAt.counted guarded.1 fun _ _ checked => by
                      simpa [CertiLean.Runtime.setsGuarded] using checked)
                  (fun _ _ _ _ _ _ _ _ held relation step _ _ _ assignment =>
                    (keeps late).objectSet relation.runtime step assignment held)
                  nextCounted)
  | persistentDec refinement _ nextRecursive =>
      obtain ⟨rfl, safeNext⟩ := safe.dec active
      exact RouteStep.persistentDecWith (primitives := { primitives with call := R })
        ⟨refinement.decrement, refinement.delete⟩
        (nextRecursive active scope safeNext returnsReady.decrement_next same bodies grows)
  | setTag includes header _ nextRecursive =>
      exact RouteStep.setTagWith (primitives := { primitives with call := R })
        environment includes (keeps late) header
        (nextRecursive active scope safe (by cases returnsReady; assumption) same bodies grows)
  | scalarSet includes setters littleEndian fit aligned _ nextRecursive =>
      exact RouteStep.scalarSetWith (primitives := { primitives with call := R })
        environment includes (keeps late) setters
        littleEndian fit aligned
        (nextRecursive active scope safe (by cases returnsReady; assumption) same bodies grows)
  | usizeSet includes setters fit _ nextRecursive =>
      exact RouteStep.usizeSetWith (primitives := { primitives with call := R })
        environment includes (keeps late) setters fit
        (nextRecursive active scope safe (by cases returnsReady; assumption) same bodies grows)
  | delete includes header refinement _ nextRecursive =>
      exact RouteStep.deleteWith (primitives := { primitives with call := R })
        includes ⟨refinement.decrement, refinement.delete⟩ (run late).programInput callee.functionNames
        header (keeps late)
        (nextRecursive active scope safe (by cases returnsReady; assumption) same bodies grows)
  | jp allowed fresh _ _ bodyRecursive nextRecursive =>
      exact LocatedRecursiveWith.joinPoint
        ((nextRecursive active (under := true) nofun safe.join.2 returnsReady.joinPoint_next same
            (bodies.insert fresh fun _ bodySame _ _ _ _ _ _ bodyGrows =>
              LocatedRecursiveWith.counted_of_withCounts (otherType := default)
                (bodyRecursive active scope safe.join.1 returnsReady.joinPoint_body
                  bodySame bodies bodyGrows))
            (grows.insert _)).mono_holds
          fun state (guarded : CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state _) =>
            guarded.joinPoint)
  | @jmp _ target declaration arguments allowed header declared =>
      have found : sourceJoins target = some declaration := grows declared
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (JumpStructuralEnvironment.countedJumpRecursiveWith environment header
          (structural allowed)
          (fact := InvariantHolds (some fun state =>
            CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state (.jmp target arguments)))
          (bodyFact := fun state =>
            CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state declaration.value)
          (fun other _ _ _ guarded evaluated bound => by
            obtain rfl := Option.some.inj (other.symm.trans found)
            exact CertiLean.Runtime.InPlaceAtWith.jump guarded found evaluated bound)
          (keeps late).jump
          (fun other _ bodySame _ _ _ _ bodyLowering => by
            obtain rfl := Option.some.inj (other.symm.trans found)
            exact bodies declared (bodySame.trans same) bodyLowering grows))
  | scalarIf discriminantType route _ armsRecursive =>
      exact LocatedRecursiveWith.scalarIfJoinsSelected
        (armInvariant := fun alternative =>
          some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state alternative.getCode)
        (run late).compatibility discriminantType route
        (fun _ _ _ _ guarded read selection =>
          CertiLean.Runtime.InPlaceAtWith.cases guarded read rfl selection)
        (fun alternative member _ _ _ _ _ =>
          armsRecursive alternative member active scope (safe.arm member) (returnsReady.alternative member)
            ((ClightSemantics.Continuation.callContinuation_afterSourceSeq _ _).trans same) bodies
            grows)
  | scalarSwitch lookup uint8 route _ armsRecursive =>
      exact RouteStep.scalarSwitchWith (primitives := { primitives with call := R })
        lookup uint8 route fun alternative member _ _ armSame =>
        armsRecursive alternative member active scope (safe.arm member)
          (returnsReady.alternative member) (armSame.trans same) bodies grows
  | @objectCases _ typeName resultType discriminant alternatives discriminantType allowed layer
      lookup objectType bounded _ armsRecursive =>
      subst same
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedRecursiveWith.of_run
          (LocatedEntryRelation.countedObjectTagJoinsRecursive
            (primitives := { primitives with call := R })
            slice identifier leanObjectType (run late).compatibility
            (callee.functionNames.objectTagLocalAbsent (allocated allowed)
              (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
            lookup objectType
            (ObjectTagCalleeRuns.of_others (premise := ties late) slice
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
              (fun _ _ _ held => others late allowed held)
              fun _ _ held read =>
                ObjectHeaderDiscriminant.of_cases (primitives := { primitives with call := R })
                  lookup objectType bounded held.2.1 held.2.2 read)
            (fun alternative member _ _ _ _ _ _ armSame _ =>
              (LocatedRecursiveWith.counted_of_withCounts (otherType := default)
                (armsRecursive alternative member active scope (safe.arm member)
                  (returnsReady.alternative member) armSame bodies grows)).of_fact_imp fun _ held =>
                    CertiLean.Runtime.InPlaceAtWith.arm held.1.1 member fun _ _ equal => by
                      subst equal
                      obtain ⟨value, read, tagged⟩ := held.2
                      exact ⟨value, read, CertiLean.Runtime.Value.caseTag?_of_readTag? tagged⟩)
            (by
              intro premise listed
              rcases List.mem_singleton.mp listed with rfl
              exact (keeps late).preserveTarget)))


/--
**Every body of the counted route has the counted simulation to a return, for all programs.** Let
`run` give the steps of the single nodes of the body of `callee` at the calls `R` (`CountedRun`) and
`good` be a tie with the step law of the route (`keeps`), over primitives that keep counted objects
counted and constructors constructors (`keepsInPlace`). Then every `code` that is `RouteBodyReady`
under the join points `env`, with returns of the type `returnType`, simulates to `result` in
`bodyState` with the entry premise `WithCounts 0 good`, from every source state at which the setter
check and the deletion check hold (`InPlaceAt`), under every execution continuation with the call
continuation `callContinuation` at which the join bodies of `env` hold (`bodies`), before every
Clight tail and under every source join environment that extends `env`. Each kind of node asks the
rest only when its flag is set:

* `drops`: the tie gives the kinds of the objects that a release may reach and the headers of the
  big numbers (`released`, `bigHeaders`);
* `tags`: the tie gives the tags of the objects that are no constructors (`others`), and the locals
  are those of an entry of the emitted function (`allocated`), so none is `lean_obj_tag`;
* `scalars`: the tie gives the scalar areas of the constructor objects (`scalarHeap`);
* `closures`: the tie gives the closures of the heap, and the applications of the primitives are
  runs of `lean_apply_n` (`closureNodes`);
* `joins`: the jumps have the structural environment of the function at `root` (`structural`);
* `tails`: every self tail call restarts the body (`restarts`).

An `unreach` has no run to a returned value. Nothing is asked of the counts or the locals.
-/
theorem RouteBodyReady.recursiveWith {fieldReads : Bool} {gives : Source.Model.ForeignAnswers}
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {good within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins drops tags scalars closures : Bool}
    {excluded : List Name}
    {checked : List (Decl .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {staticValue cellValue : Name → SourceValue}
    (run :
      CountedRun gives certified program runtime projectionIds P primitives functions callee R good
        (fun _ _ _ => True) within pointers cells checked reserved rootMemory returnType
        targetLocals rootAllocation staticValue cellValue excluded)
    {codes : Name → Value}
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    (keepsInPlace : CertiLean.Runtime.Primitives.KeepsInPlace { primitives with call := R })
    (released :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory →
          ReleasedTie allocation state memory)
    (bigHeaders :
      drops = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory →
          MpzHeaders allocation state memory)
    (others :
      tags = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation state memory →
          OtherHeaders allocation.embedding state.heap memory)
    (scalarHeap :
      scalars = true → ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄, good allocation state memory →
          ScalarHeapReady allocation state memory)
    (closureNodes :
      closures = true →
        ClosureNodes program runtime projectionIds callee.directContext codes
          primitives.applyClosure 0 good within)
    (allocated :
      tags = true →
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
          callee.lowered.function targetLocals)
    {functionContinuation callContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {root : Option LexicalRoot}
    (structural :
      joins = true →
        JumpStructuralEnvironment program runtime projectionIds callee.directContext
          callee.lowered functionContinuation root)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (argumentArray : Array (Arg .impure)) (resultId : FVarId),
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)))
    {result : CertiLean.Runtime.Value} {bodyState : CertiLean.Runtime.State}
    {env : JoinEnv} {code : Code .impure}
    (ready :
      RouteBodyReady certified program runtime projectionIds P primitives functions callee pointers
        cells tails joins drops tags scalars closures excluded checked env code)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    (same : executionContinuation.callContinuation = callContinuation)
    (bodies :
      JoinBodies program runtime { primitives with call := R } projectionIds
        callee.directContext callee.lowered functionContinuation callContinuation targetLocals
        rootAllocation reserved rootMemory
        (fun sourceJoins declaration =>
          [CountsReady 0,
            fun _ state _ =>
              CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state declaration.value,
            good])
        (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
          (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
            projectionIds callContinuation targetLocals rootAllocation))
        (.returned result bodyState) env root)
    {sourceJoins : JoinEnv} (grows : JoinEnv.Extends sourceJoins env)
    {clightTail : List Clight.Statement} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state code) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds callContinuation targetLocals rootAllocation))
      code clightTail root [WithCounts 0 good] :=
  RouteBodyReady.recursivePhased (fieldReads := fieldReads) (split := false)
    (staticValue := staticValue) (cellValue := cellValue)
    (ties := fun _ => good) (before := excluded) (late := false) (under := true)
    (fun _ => rfl) (fun _ _ _ held => held) (fun late => by cases late <;> exact run)
    (fun _ => keeps) keepsInPlace released bigHeaders (fun _ => others) (fun _ => scalarHeap) closureNodes allocated
    structural (fun _ => restarts) ready nofun nofun nofun returnsReady same bodies grows

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc RouteBodyReady.recursiveWith]
theorem RouteBodyReady.recursive : in_place_type% RouteBodyReady.recursiveWith :=
  @RouteBodyReady.recursiveWith false

end CertiLean.CompCert.V318.Concrete.Runtime
