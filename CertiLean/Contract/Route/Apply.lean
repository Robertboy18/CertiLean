/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CodePointers
public import CertiLean.Contract.Counted.Run
public import CertiLean.Contract.Route.ProjectionType
public import CertiLean.Contract.Route.Steps
public import CertiLean.Simulation.Concrete.Closure.ApplyNode

/-!
# The steps of the counted route at the nodes that build and apply closures

A partial application `let y := pap f xs` allocates the closure of `f` over the values of `xs`, and
an application `let y := g x₁ … xₙ` of a local `g` calls `lean_apply_n`. The first writes the block
of a closure and the second reads it, so the tie of the body relates each closure of the heap to its
block at one code map (`CodePointers`).

* `ClosureNodes`: what a tie gives the two nodes.
* `CalleeBodyReadyWith.pap_inv`: what the certificate of a partial application gives its step.
* `RouteStep.pap`, `RouteStep.apply`: the steps of the two nodes, in the form of the steps of
  `CertiLean.Contract.Route.Nodes`.

| step | node | what the check of a body must establish |
|---|---|---|
| `pap` | `let y := pap f xs` | an object type, and fewer than `2 ^ 16` parameters of `f` |
| `apply` | `let y := g x₁ … xₙ` | object types, and `1 ≤ n ≤ closureMaxArgs` |

The step of an application is that of the *source* application: its premise `applications` speaks of
the source applications `applyClosure` of the primitives only. At the applications of the model, of
exactly the missing arguments (`MatchedApplyClosure`), a body that applies a closure to fewer or to
more arguments has no source run there, so a claim over them is silent on such a run.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- **What the tie `good` gives the nodes that build and apply closures**, in a body with the
context `directContext`, at the code map `codes` and the source applications `applyClosure`. The
called functions may also read what the premise `within` says of every memory of the body, for
example that the once cells of the program are filled. -/
structure ClosureNodes (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (directContext : Direct.Context)
    (codes : Name → Value)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (headroom : Nat)
    (good within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  /-- The closures of the heap are related to their blocks at `codes`. -/
  closureHeap :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
      good allocation state memory →
        EmbeddedClosureHeapRelation allocation.embedding codes state.heap memory
  /-- The code map gives each function of a partial application the pointer to its C function. -/
  codePointers : CodePointers program directContext codes
  /-- Every source application is a run of `lean_apply_n` that keeps the counts and the tie. -/
  applications :
    CountedApplicationsRefineWith runtime projectionIds codes applyClosure headroom
      [good, within]
  /-- Every source application returns an object. -/
  resultsObjects :
    ∀ {closure : CertiLean.Runtime.Value} {arguments : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      applyClosure closure arguments state finalState result → result.IsObject

/-- The certificate of a partial application `let y := pap f xs`, as the step of the counted route
reads it: the layer and the header of `lean_alloc_closure` and `lean_closure_set`, the C function of
`f` and its arity, the partial applications of the primitives, and `lean_box` when an argument is
erased. Every other certificate of a `let` is for another value. -/
theorem CalleeBodyReadyWith.pap_inv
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
    {declaration : LetDecl .impure} {next : Code .impure}
    {functionName : Name} {arguments : Array (Arg .impure)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells tails drops (.let declaration next))
    (programInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (valueShape : declaration.value = .pap functionName arguments) :
    ∃ info : Direct.FunctionInfo,
      Nonempty
          (PapLetSetting certified program runtime callee.directContext
            callee.lowered.function) ∧
        Nonempty
          (PartialApplicationSourceFunction callee.directContext LP64ClightContext.context
            functionName info) ∧
        info.signature.params.size < 2 ^ 16 ∧
        (∀ {values : List CertiLean.Runtime.Value} {state state' : CertiLean.Runtime.State}
          {result : CertiLean.Runtime.Value},
          primitives.partialApply functionName values state state' result →
            CertiLean.Runtime.PartialApplication functionName info.signature.params.size values
              state state' result) ∧
        Direct.isObjectType declaration.type = true ∧
        (Arg.erased ∈ arguments.toList →
          Nonempty (PapLetBoxSetting runtimeHeader callee.lowered.function)) := by
  cases ready
  case pap info _ _ includes header allocationAbsent setterAbsent papCallee partialApply
      erasedBox shape objectResult _ =>
    obtain ⟨rfl, rfl⟩ : _ = functionName ∧ _ = arguments := by
      simpa using shape.symm.trans valueShape
    refine ⟨info,
      ⟨⟨programInput, includes, header, compatibility, allocationAbsent, setterAbsent⟩⟩,
      ⟨papCallee.source⟩, papCallee.arityFit, partialApply, objectResult, fun erased => ?_⟩
    obtain ⟨boxHeader⟩ := erasedBox erased
    exact ⟨boxHeader,
      callee.functionNames.runtimeIdentifierAbsent Clight1.BoxHeader.boxName
        boxHeader.boxIdentifier BoxFunctionNames.boxGeneratedNameSeparation
        boxHeader.runtime.initialization.boxIdentifier_eq⟩
  all_goals exfalso
  all_goals first
    | exact nomatch valueShape.symm.trans (‹CallLet _ _ _ _ _› : CallLet ..).value_eq
    | exact nomatch valueShape.symm.trans (‹ExternCallLet _ _ _ _ _› : ExternCallLet ..).value_eq
    | exact nomatch valueShape.symm.trans
        (‹ErasedExternCallLet _ _ _ _› : ErasedExternCallLet ..).value_eq
    | exact nomatch valueShape.symm.trans
        (‹OrdinaryCallLet _ _ _ _› : OrdinaryCallLet ..).value_eq
    | exact nomatch valueShape.symm.trans (‹SelfTailSite _ _ _› : SelfTailSite ..).value_eq
    | exact nomatch valueShape.symm.trans (‹OrderedTail _ _ _› : OrderedTail ..).value_eq
    | exact nomatch valueShape.symm.trans
        (‹SelfTailBufferedSite _ _ _› : SelfTailBufferedSite ..).value_eq
    | (simp_all; done)

namespace RouteStep

section ProjectionFacts

variable {fieldReads : CertiLean.Runtime.DeleteReads}

open CertiLean.Runtime (InPlaceAtWith)

variable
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
  {primitives : CertiLean.Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {callee : JoinedCallee program runtime}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation}
  {reserved : Block → Prop}
  {rootMemory : Memory.State}
  {returnType : Expr}
  {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
  {resultRelation :
    ExecResult (CertiLean.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
  {clightTail : List Clight.Statement}
  {root : Option LexicalRoot}
  {headroom : Nat}
  {scalars : Bool}
  {codes : Name → Value}
  {good within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {declaration : LetDecl .impure}
  {next : Code .impure}
  (nodes :
    ClosureNodes program runtime projectionIds callee.directContext codes primitives.applyClosure
      headroom good within)
  (keepsInPlace : primitives.KeepsInPlace)
  (keeps : KeepsRouteStep scalars projectionIds codes good)

set_option quotPrecheck false in
/-- `Simulates code`: the simulation of the counted route for `code` in the body of `callee`, before
the Clight statements `clightTail`. -/
local notation "Simulates " code:max =>
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
    (some fun state => InPlaceAtWith fieldReads sourceJoins state code) program runtime primitives
    projectionIds callee.directContext callee.lowered functionContinuation executionContinuation
    targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
    [WithCounts headroom good]

include nodes keepsInPlace keeps

/-- A partial application `let y := pap f xs`: the call `lean_alloc_closure(f, arity, n)` and one
call `lean_closure_set` for each argument, after `lean_box(0)` for an erased one (`boxSetting`). The
new closure is related to its block at the code map of the tie, and starts at the count `1`
(`room`). -/
theorem papWith
    (setting :
      PapLetSetting certified program runtime callee.directContext callee.lowered.function)
    {functionName : Name} {info : Direct.FunctionInfo} {arguments : Array (Arg .impure)}
    (source :
      PartialApplicationSourceFunction callee.directContext LP64ClightContext.context functionName
        info)
    (arityFit : info.signature.params.size < 2 ^ 16)
    (partialApply :
      ∀ {values : List CertiLean.Runtime.Value} {state state' : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        primitives.partialApply functionName values state state' result →
          CertiLean.Runtime.PartialApplication functionName info.signature.params.size values
            state state' result)
    (valueShape : declaration.value = .pap functionName arguments)
    (objectResult : Direct.isObjectType declaration.type = true)
    (boxSetting :
      Arg.erased ∈ arguments.toList →
        Nonempty (PapLetBoxSetting runtimeHeader callee.lowered.function))
    (room : 1 + headroom < 2 ^ 31)
    (nextRecursive : Simulates next) :
    Simulates (.let declaration next) :=
  let papCallee : PapLetCallee program runtime callee.directContext codes functionName info :=
    ⟨source, arityFit, nodes.codePointers source⟩
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedPapLetRecursiveWith (certified := certified) setting papCallee
      partialApply valueShape objectResult boxSetting room
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.let declaration next)))
      (nextFact := InvariantHolds (some fun state => InPlaceAtWith fieldReads sourceJoins state next))
      (fun checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
      (fun relation run held =>
        KeepsClosureAllocation.papLet papCallee keeps.closure run relation (nodes.closureHeap held)
          held)
      (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- An application `let y := g x₁ … xₙ` of the local `g`, `1 ≤ n ≤ closureMaxArgs`: the call
`lean_apply_n(g, x₁, …, xₙ)`, with `lean_box(0)` for an erased argument (`erasedBox`). The call runs
as the source application of the primitives (`nodes`), which may run any function of the program.
The premise `within` holds at every memory that a body in the root frame reaches (`rooted`). -/
theorem applyWith
    (programInput : program.input = certified.program)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (rooted :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation →
          rootMemory.PreservesReservedBlocks reserved memory → within allocation state memory)
    {closure : FVarId} {arguments : Array (Arg .impure)}
    {arity : ClosureApplicationHeaderClight.FixedArity}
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
    (nextRecursive : Simulates next) :
    Simulates (.let declaration next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedRecursiveWith.applyLetWithin (within := [within]) programInput compatibility
      (fun held => nodes.closureHeap held) nodes.applications nodes.resultsObjects
      keeps.preserveTarget keeps.letAssign (List.forall_mem_singleton.mpr rooted) header valueShape
      size_eq objectType bounded argumentTypes erasedBox
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.let declaration next)))
      (nextFact := InvariantHolds (some fun state => InPlaceAtWith fieldReads sourceJoins state next))
      (fun checked _ evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
      (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

end ProjectionFacts

/-! ### Steps with the original projection policy -/

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc papWith]
theorem pap : in_place_type% papWith :=
  @papWith false

@[inherit_doc applyWith]
theorem apply : in_place_type% applyWith :=
  @applyWith false

end RouteStep

end CertiLean.CompCert.V318.Concrete.Runtime
