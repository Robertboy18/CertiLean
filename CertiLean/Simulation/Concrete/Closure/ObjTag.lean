/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.CoveredCases
import CertiLean.Simulation.Concrete.Closure.BigCases
import CertiLean.Simulation.Concrete.Closure.Borrow
import CertiLean.Simulation.Concrete.Closure.ObjTagFacts
import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
import CertiLean.Simulation.Concrete.Closure.OwnedBody
import CertiLean.Simulation.Concrete.Closure.Projection
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Concrete.Closure.Shared
import CertiLean.Simulation.Concrete.Closure.SpineLive
import CertiLean.Runtime.Contract.OwnedBigCheck

/-!
# Object `cases` in front of closure applications

The closure simulations (`ClosureCountedRecursive`, `Closure/ApplicationLet.lean`) of the bodies of
`ClosureBodyReady` and `ClosureOwnedBodyReady` branch only on `UInt8` discriminants. This module
adds a `cases` on a local of object type, which the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` or to `switch (lean_obj_tag(x)) { ... }`; its step is
`LocatedEntryRelation.countedObjectTagRecursive` (`Heap/CountedObjTag.lean`) at the closure heap
relation, which survives the `lean_obj_tag` call
(`EmbeddedClosureHeapRelation.keepsPreserveTarget`):

* `ClosureCasesReadyOn … applies kinded owned borrowed room tagged shared code`: `code` is a
  `ClosureOwnedBodyReady` run from the owned locals `owned`, the borrowed locals `borrowed` and the
  room `room` (`owned`), or, at a runtime with the object-tag layer (`ObjectTagLayer`), a `cases`
  on a local among `tagged` of object type whose arms emit no join point and are such codes
  (`objectCases`), or a decrement `dec x 1 c false none` of a local `x` among `shared` in front of
  such a code over `shared.erase x` (`decrementShared`), or, when `applies` is `true`, a closure
  application `let y := f y₁ … yₙ` that consumes owned locals, as in `ClosureOwnedBodyReady.apply`,
  with no shared local, in front of such a code over the owned locals `y` and the rest
  (`apply`), or a nonpersistent increment `inc x n c false` of an owned or borrowed local `x`, at a
  runtime with the reference-count layer, in front of such a code over `n` more owned copies of `x`
  and `n` less room (`increment`), or, with no shared local, a decrement `dec x 1 c false none` of
  an owned local `x` in front of such a code over `owned.erase x`, when every local of `tagged` is
  an owned local other than `x` (`decrementOwned`), or a field projection `let y := x.i` of an
  owned or borrowed local `x` in front of such a code over `y` among the borrowed locals
  (`projection`), or, at a runtime with the object-tag layer, a `cases` on an owned or borrowed
  local among `kinded` of object type whose arms emit no join point and are such codes
  (`objectCasesKinded`), or the same `cases` on an owned or borrowed local with positions in
  `spines` (`objectCasesSpine`); no closure application and no projection rebinds a local of
  `kinded`.
  `ClosureCasesReadyWith … applies` is `ClosureCasesReadyOn … applies []`, and
  `ClosureCasesReady` is `ClosureCasesReadyWith` at `applies := false`;
* the source facts of these cases and the steps that keep them (`TaggedApart`, `KindedBounded`,
  the decrements and increments of `ObjectTagDiscriminant`, `ClosureCountedRecursive.strengthen`)
  are in `Closure/ObjTagFacts.lean`;
* `ClosureCasesReadyOn.write_fact`: the fact of `ClosureCasesReadyOn.closureCountedRecursiveAt`
  survives the write of a local that is none of the locals it reads, with a value that names no
  heap object;
* `ClosureCasesReadyOn.closureCountedRecursiveAt`: the simulation of such a code at further entry
  premises `extra` and every result relation, from a simulation of the bodies of
  `ClosureOwnedBodyReady` (`leaf`) and of every `return` (`returns`), at a self tail call of the
  restart (`restarts`) and, at a contract call `let`, of the contract calls (`contractCalls`,
  which holds at the empty map `contracts := fun _ => none`);
* `ClosureCasesReadyWith.closureCountedRecursive`: its closure simulation at headroom 0 and the
  fact `OwnedLocalsReady owned borrowed · closures ∧ CountsFit room` with a constructor value in
  each local of `tagged`, values of `shared` that are `SharedValues` and, when `applies` is `true`,
  the constructor objects of `tagged` apart from the owned locals (`TaggedApart`), at the entry
  locals of the emitted function, at every `closures` that is `false` when `shared` is not empty
  (an owned local then reaches constructors only, so a shared release keeps its counts);
  `ClosureCasesReady.closureCountedRecursive` is the same at `applies := false`, without the last
  conjunct;
* `ClosureCasesReadyOn.closureCountedRecursiveOn`: the same simulation at further entry premises
  `extra` (`ClosureCountedRecursiveWith`), which the closure applications of the certificate keep
  (`CountedApplicationsRefineWith`) and every step of the body keeps (`KeepsPreserveTarget`,
  `KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`, `KeepsIncrementZero`,
  `KeepsLetAssign`), with `KindedBounded kinded` in the fact and, when `kinded` is not empty, a
  premise of `extra` that gives `OtherHeaders` (`ClosureCountedRecursiveWith.objectTagOthers`);
  `ClosureCasesReadyWith.closureCountedRecursiveWith` is it at `kinded := []`, and
  `ClosureCasesReadyWith.closureCountedRecursive` is that at `extra := []`;
  `ClosureCasesReadyOn.closureCountedRecursiveOn` holds at every map `contracts`, whose contract
  calls are primitive calls, since a closed call of a name that no declaration of `P` has is one
  (`Source.closedCall_prim_of_undeclared`), that refine over `contracts` (`contractsRefine`);
* the counted calls of generated functions whose bodies are such codes
  (`ClosureCasesReadyOn.closureCountedCallRunToOn` and its instances) are in
  `Closure/ObjTagRun.lean`.

The results hold for every program, runtime, primitives, continuation and code map.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

/-- A straight-line path that tracks which retained local roots each borrowed projection.
Only the path needs these links. The continuation uses ordinary owned and borrowed lists. -/
inductive BorrowPrefix
    (runtimeHeader : Program.HeaderBoundary)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (callee : GeneratedCallee program runtime) (applies : Bool)
    (kinded : List FVarId) (spines : List (FVarId × List Nat))
    (tagged shared finalOwned finalBorrowed : List FVarId)
    (finalRoom : Nat) (final : Code .impure) :
    List FVarId → List FVarId → Nat → List (FVarId × FVarId) → Code .impure → Prop where
  | done {links : List (FVarId × FVarId)} :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final finalOwned finalBorrowed finalRoom links final
  | applyErased
      {owned borrowed : List FVarId} {room : Nat} {links : List (FVarId × FVarId)}
      {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
      {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest : List FVarId}
      (allowed : applies = true)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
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
      (arguments_eq : arguments.toList.filter (· != .erased) = consumed.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (unshared : shared = [])
      (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
      (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
      (keepsShapes : spines ≠ [] ∨ links ≠ [] → ApplicationsKeepFrameShapes primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ declaration.fvarId.name)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          (declaration.fvarId :: rest) (links.map Prod.fst) room [] next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned borrowed room links (.let declaration next)
  | increment
      {owned borrowed : List FVarId} {room : Nat} {links : List (FVarId × FVarId)}
      {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          (List.replicate count objectId ++ owned) borrowed room links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned borrowed (room + count) links (.inc objectId count check false next)
  | decrementOwned
      {owned borrowed : List FVarId} {room : Nat} {links : List (FVarId × FVarId)}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ owned)
      (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
      (unshared : shared = [])
      (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ owned.erase objectId)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          (owned.erase objectId) (links.map Prod.fst) room links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned borrowed room links (.dec objectId 1 check false none next)
  | decrementOwnedKnown
      {owned borrowed : List FVarId} {room : Nat} {links : List (FVarId × FVarId)}
      {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (fit : objects < 2 ^ 32)
      (member : objectId ∈ owned)
      (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
      (unshared : shared = [])
      (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ owned.erase objectId)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          (owned.erase objectId) (links.map Prod.fst) room links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned borrowed room links (.dec objectId 1 check false (some objects) next)
  | projection
      {owned borrowed : List FVarId} {room : Nat} {links newLinks : List (FVarId × FVarId)}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesPass : spinesProjected spines declaration.fvarId objectId index = true)
      (track : ∀ p ∈ newLinks, p.2.name ≠ declaration.fvarId.name ∧
        (p = (declaration.fvarId, objectId) ∨ p ∈ links ∧ p.1.name ≠ declaration.fvarId.name))
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned (declaration.fvarId :: borrowed) room newLinks next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final
          owned borrowed room links (.let declaration next)

/-- The original borrowing rule for applications with only local arguments.
Its argument equation excludes erased slots and preserves every consumed local. -/
theorem BorrowPrefix.apply
    {runtimeHeader : Program.HeaderBoundary}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {applies : Bool}
    {kinded : List FVarId} {spines : List (FVarId × List Nat)}
    {tagged shared finalOwned finalBorrowed : List FVarId}
    {finalRoom : Nat} {final : Code .impure}
    {owned borrowed : List FVarId} {room : Nat} {links : List (FVarId × FVarId)}
    {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest : List FVarId}
    (allowed : applies = true)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (arguments_eq : arguments.toList = consumed.map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
    (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
    (unshared : shared = [])
    (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
    (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
    (keepsShapes : spines ≠ [] ∨ links ≠ [] → ApplicationsKeepFrameShapes primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ declaration.fvarId.name)
    (tail :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
        tagged shared finalOwned finalBorrowed finalRoom final
        (declaration.fvarId :: rest) (links.map Prod.fst) room [] next) :
    BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
        tagged shared finalOwned finalBorrowed finalRoom final
        owned borrowed room links (.let declaration next) :=
  BorrowPrefix.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
    (by simp [arguments_eq])
    (by rw [arguments_eq, List.filter_map]
        exact congrArg _ (List.filter_eq_self.mpr fun _ _ => rfl))
    perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes
    rooms valid tail

/--
`ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
applies kinded tails spines contracts owned borrowed room tagged shared code`: when `tails` is
`false` (`untailed`), `code` is certified by `ClosureOwnedBodyReady … paps owned borrowed room`
(`owned`),
or `code` is a `cases` on a local
`discriminant` among `tagged` (`member`), of object type in the context of `callee`
(`discriminantObject`), at a runtime with the object-tag layer (`layer`), whose arms emit no join
point (`armsJoins`) and are certified by
`ClosureCasesReadyOn … tagged shared` (`armsReady`), or `code` is a decrement
`dec x 1 c false none` of a local `x` among `shared` (`member`), the locals whose objects another
reference keeps alive, at a runtime with the reference-count layer, in front of a code certified by
`ClosureCasesReadyOn … tagged (shared.erase x)` (`decrementShared`), or, when `applies` is
`true` (`allowed`) and `shared` is empty (`unshared`), `code` is a closure application
`let y := f y₁ … yₙ` with the arguments of `ClosureOwnedBodyReady.apply`
(`owned` a permutation of `f :: [y₁, …, yₙ] ++ rest`), whose result `y` is not a local of `tagged`
(`outside`), for primitives whose closure applications also keep the objects that their worklist
does not reach (`Runtime.ApplicationsKeepUnreached`), in front of a code certified by
`ClosureCasesReadyOn … (y :: rest) [] room tagged []` (`applyErased`), or the same closure application,
where erased arguments may occur beside `y₁ … yₙ` (`erasedBox`, as in
`ClosureOwnedBodyReady.apply`), for primitives whose closure applications return constructor values
(`ApplicationsReturnConstructors`), at a runtime with the object-tag layer, in front of a `cases` on
its result `y` of object type whose arms emit no join point and are certified by
`ClosureCasesReadyOn … (y :: rest) [] room tagged []` (`applyCases`), or `code` is a nonpersistent
increment `inc x n c false` by `n ≤ LEAN_RC_INC_MAX`
of a local `x` among `owned` or `borrowed` (`source`), at a runtime with the reference-count layer,
in front of a code certified by `ClosureCasesReadyOn … (List.replicate n x ++ owned) borrowed
room tagged shared` (`increment`), as in `ClosureOwnedBodyReady.increment`, at room `room + n`, or,
when `shared` is empty (`unshared`), `code` is a decrement `dec x 1 c false none` of an owned local
`x` (`member`), at a runtime with the reference-count layer, with every local of `tagged` owned
other than `x` (`taggedOwned`), in front of a code certified by
`ClosureCasesReadyOn … (owned.erase x) [] room tagged []` (`decrementOwned`), or `code` is a
field projection `let y := x.i` of an owned or borrowed local `x` (`source`) with an object type,
whose name `y` is none of `owned`, `tagged` and `shared` (`fresh`, `outside`, `sharedFresh`), at the
projection identifiers of the generated-main inline header, in front of a code certified by
`ClosureCasesReadyOn … owned (y :: borrowed) room tagged shared` (`projection`), as in
`ClosureOwnedBodyReady.projection`, or `code` is a `cases` on a local `discriminant` among `kinded`
(`member`) that is owned or borrowed (`live`), with the other fields of `objectCases`
(`objectCasesKinded`), so that its value may be a scalar or a heap object of any kind, or `code` is
`let y := unbox x` at a scalar type (`scalar`), whose name `y` is none of `owned`, `tagged`,
`kinded`, `shared` and the locals of `spines` (`fresh`, `outside`, `kindedOutside`, `sharedFresh`,
`spinesOutside`), in front of a code certified at the same lists (`unbox`), or `code` is a `cases`
on a local of type `uint8` emitted as an `if` or `switch` (`route`), whose arms emit no join points
and are certified at the same lists (`scalarIf`, `scalarSwitch`), or, when `tails` is `true`
(`allowed`), `code` is a
self tail call of `callee` (`site`) whose arguments are spine values at the positions of their
parameters in `spines` (`passed`, `spinesPassed`) and take every owned local into the call
(`moved`, `movedArguments`) (`selfTail`), or `code` is the `return` of a local (`ret`), or
`code` is a `let` of an unboxed scalar literal (`valueShape`, `scalarLiteral`) for primitives whose
literal steps are the concrete literal relation (`literalRefinement`), whose name is none of
`owned`, `tagged`, `kinded`, `shared` and the locals of `spines` (`fresh`, `outside`,
`kindedOutside`, `sharedFresh`, `spinesOutside`), in front of a code certified at the same lists
(`literal`), or `code` is a `cases` on a local `discriminant` with positions in `spines` (`member`)
that is owned or borrowed (`live`), with the other fields of `objectCases` (`objectCasesSpine`), so
that its value is a constructor value (`LiveSpines.objectTag`), or `code` is `let y := f xs` of a
contract primitive `f` that the map `contracts` takes to its C function, whose calls keep the
state and return no heap reference (`ContractLet`) and that no declaration of `P` defines
(`moduleFree`),
whose name `y` is none of `owned`, `tagged`, `kinded`, `shared` and the locals of `spines`, in
front of a code certified at the same lists (`contractLet`), or `code` is `let y := n` of a natural
literal `n < UInt32.size` with an object-represented destination, a boxed scalar, whose name `y`
is none of those lists, in front of a code certified with `y` owned too (`natural`), or, when
`tails` is `false` (`untailed`), `code` is `let m := f xs` of a function `f` of `contracts` that no
declaration of `P` defines (`undeclared`), whose source call keeps the state or allocates one big
number (`grows`), whose name `m` is none of `owned`, `borrowed` and `tagged`, in front of a code
certified by `ClosureBigCasesReadyOn` at `m` (`natArith`), or `code` is certified at the
same lists but the tagged locals `kept`, each of them a local of `tagged` (`keptTagged`), so
that a release of a tagged local can follow (`forget`). The bodies of
`ClosureOwnedBodyReady` have their simulation at the counted result relation only, so `owned` stays
out of the certificates with self tail calls; `ret` and `literal` end those. The closure
applications and the projections write no local of `kinded` (`kindedOutside`). The locals of
`spines` hold constructor values along their positions (`LiveSpines`): a projection keeps that
(`spinesPass`, `spinesProjected`), and a closure application writes no local of `spines`
(`spinesFresh`) and, when `spines` is not empty, keeps the shapes that the frame reaches
(`keepsShapes`).
-/
inductive ClosureCasesReadyOn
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
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name) (applies : Bool)
    (kinded : List FVarId) (tails : Bool) (spines : List (FVarId × List Nat))
    (contracts : Name → Option Clight.Function) :
    List FVarId → List FVarId → Nat → List FVarId → List FVarId → Code .impure →
      optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
        (fun _ _ _ _ => True) → optParam Bool false → Prop where
  /-- Borrow through a path while retaining the owning roots. -/
  | retain
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {body : Code .impure} {finalOwned finalBorrowed : List FVarId}
      {finalRoom : Nat} {final : Code .impure}
      (path :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final owned borrowed room [] body)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
          paps applies kinded tails spines contracts finalOwned finalBorrowed finalRoom tagged shared
          final after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared body after exits
  | owned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {code : Code .impure}
      (ready :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed room code after contracts)
      (untailed : tails = false) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared code after exits
  | objectCases
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {discriminant : FVarId} {typeName : Name}
      {resultType : Expr}
      {alternatives : List (Alt .impure)}
      (member : discriminant ∈ tagged)
      (layer : ObjectTagLayer program runtime)
      (discriminantObject :
        (callee.directContext.localType discriminant).any Direct.isObjectType = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts owned borrowed room tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | decrementShared
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ shared)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed room tagged
          (shared.erase objectId) next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.dec objectId 1 check false none next) after exits
  | applyErased
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
      {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest : List FVarId}
      (allowed : applies = true)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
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
      (arguments_eq : arguments.toList.filter (· != .erased) = consumed.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (unshared : shared = [])
      (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
      (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
      (keepsShapes : spines ≠ [] → ApplicationsKeepFrameShapes primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) [] room
          tagged []
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next)
        after exits
  | applyCases
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {closure : FVarId}
      {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
      {consumed rest : List FVarId}
      (allowed : applies = true)
      (header :
        ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader arity)
      (value_eq : declaration.value = .fvar closure arguments)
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
      (arguments_eq : arguments.toList.filter (· != .erased) = consumed.map .fvar)
      (perm : owned.Perm (closure :: consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (unshared : shared = [])
      (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
      (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
      (keepsShapes : spines ≠ [] → ApplicationsKeepFrameShapes primitives.applyClosure)
      (rooms : ApplicationsKeepRoom room primitives.applyClosure)
      (returnsConstructors : ApplicationsReturnConstructors primitives.applyClosure)
      (layer : ObjectTagLayer program runtime)
      (resultObject :
        (callee.directContext.localType declaration.fvarId).any Direct.isObjectType = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) [] room
            tagged []
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩)))
        after exits
  | increment
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (List.replicate count objectId ++ owned)
          borrowed
          room tagged
          shared next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed (room + count) tagged shared
        (.inc objectId count check false next) after exits
  | decrementOwned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ owned)
      (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
      (unshared : shared = [])
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (owned.erase objectId) [] room tagged []
          next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.dec objectId 1 check false none next) after exits
  | projection
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesPass : spinesProjected spines declaration.fvarId objectId index = true)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned (declaration.fvarId :: borrowed)
          room
          tagged shared
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next)
        after exits
  | decrementOwnedKnown
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (fit : objects < 2 ^ 32)
      (member : objectId ∈ owned)
      (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
      (unshared : shared = [])
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (owned.erase objectId) [] room tagged []
          next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.dec objectId 1 check false (some objects) next) after exits
  | objectCasesKinded
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {discriminant : FVarId} {typeName : Name}
      {resultType : Expr}
      {alternatives : List (Alt .impure)}
      (member : discriminant ∈ kinded)
      (live : discriminant ∈ owned ∨ discriminant ∈ borrowed)
      (layer : ObjectTagLayer program runtime)
      (discriminantObject :
        (callee.directContext.localType discriminant).any Direct.isObjectType = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts owned borrowed room tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | unbox
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId} {type : Expr}
      {surface : Surface.CType} {destinationClightType : Clight.CType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (scalar : ScalarUnbox type surface destinationClightType)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = type)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed room tagged shared next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next)
        after exits
  | scalarIf
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts owned borrowed room tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | scalarSwitch
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts owned borrowed room tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | selfTail
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : tails = true)
      (site : SelfTailSite callee.directContext declaration next)
      (header :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (passed :
        spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
          site.argumentArray.toList = true)
      (moved : movedArguments owned site.argumentArray.toList = true) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next)
        after exits
  /-- Return a heap constructor directly at a loop exit. Its fields move into the result,
  so no ownership fact for the body beyond the return is needed. -/
  | returnConstructor
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure}
      (allowed : exits = true)
      {info : CtorInfo} {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration (.return declaration.fvarId)) after exits
  /-- Transfer the owned arguments into a fresh constructor. The next step may wrap it
  in another constructor or pass it to the next iteration. -/
  | constructorOwned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat}
      {declaration : LetDecl .impure} {next : Code .impure}
      (allowed : exits = true)
      {info : CtorInfo} {arguments : Array (Arg .impure)}
      {consumed rest : List FVarId}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (perm : owned.Perm (consumed ++ rest))
      (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
      (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (noKinds : kinded = [])
      (roomFits : 1 + room < 2 ^ 31)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
          paps applies kinded tails spines contracts (declaration.fvarId :: rest) borrowed room
          [] [] next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room [] []
        (.let declaration next) after exits
  /-- A nullary constructor exits through the scalar box header. -/
  | returnScalar
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure}
      (allowed : exits = true)
      {index : Nat}
      (boxHeader :
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration (.return declaration.fvarId)) after exits
  | ret
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      (fvarId : FVarId) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.return fvarId) after exits
  | literal
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed room tagged shared next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next)
        after exits
  | objectCasesSpine
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {discriminant : FVarId} {indices : List Nat} {typeName : Name}
      {resultType : Expr}
      {alternatives : List (Alt .impure)}
      (member : (discriminant, indices) ∈ spines)
      (live : discriminant ∈ owned ∨ discriminant ∈ borrowed)
      (layer : ObjectTagLayer program runtime)
      (discriminantObject :
        (callee.directContext.localType discriminant).any Direct.isObjectType = true)
      (armsJoins :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
            callee paps applies kinded tails spines contracts owned borrowed room tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  /-- `let y := f xs; next` of a contract primitive `f` that `contracts` takes to its C function,
  whose results hold no heap reference (`ContractLet`) and that no declaration of `P` defines
  (`moduleFree`), whose name `y` is none of `owned`, `tagged`, `kinded`, `shared` and the
  locals of `spines` (`fresh`, `outside`, `kindedOutside`, `sharedFresh`, `spinesOutside`), in
  front of a code certified at the same lists. -/
  | contractLet
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      (call :
        ContractLet program callee.directContext callee.lowered.function contracts P primitives
          declaration next)
      (moduleFree : ∀ d ∈ P, d.name ≠ call.target.name)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed room tagged shared
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next) after exits
  /-- `let y := n; next` of a natural literal `n < UInt32.size` with an object-represented
  destination, the boxed scalar `lean_box(n)` that names no heap object, whose name `y` is none
  of `owned`, `tagged`, `kinded`, `shared` and the locals of `spines` (`fresh`, `outside`,
  `kindedOutside`, `sharedFresh`, `spinesOutside`), in front of a code certified with `y` owned
  too. -/
  | natural
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
      (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
      (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (declaration.fvarId :: owned)
          borrowed room tagged shared next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next) after exits

  /-- `let m := f args; next` of a call of a function of `contracts` outside `P` (`call`,
  `undeclared`), whose source call keeps the state or allocates one big number (`grows`) and runs
  at `contracts` (`runs`), whose name `m` is none of `owned`, `borrowed` and `tagged`, in front of a
  code certified by `ClosureBigCasesReadyOn` at `m`, which holds `m` apart from the owned locals
  across decrements, increments, projections and object `cases` up to the closure applications
  that consume it; the bodies after them are owned bodies, so `tails` is `false`. -/
  | natArith
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      (untailed : tails = false)
      (call :
        CallLetTarget program callee.directContext callee.lowered.function contracts declaration)
      (undeclared : ∀ d ∈ P, d.name ≠ call.name)
      (lowering :
        ∀ {loweringState argumentState : ToClight.State}
          (destination :
            LetLocal callee.directContext LP64ClightContext.context loweringState declaration)
          {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
          {clightArguments : List Clight.Expr},
          call.arguments.toList.mapM (Direct.emitArg callee.directContext) = .ok surfaceArguments →
          surfaceArguments.length = call.function.parameters.length →
          (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
            .ok ((setup, clightArguments), argumentState) →
          ∀ fresh :
            ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
              call.function.returnType,
            ∃ surfaceFunction surfaceResult,
              Direct.emitLet callee.directContext declaration =
                  .ok [projectionSurfaceStatement destination surfaceFunction
                    surfaceArguments surfaceResult] ∧
                (ToClight.lowerStatement LP64ClightContext.context
                    (projectionSurfaceStatement destination surfaceFunction
                      surfaceArguments surfaceResult)).run loweringState =
                  .ok
                    (.sequence
                      (.sequence (Clight.Statement.makeSeq setup)
                        (.call (some fresh.identifier)
                          (.variable call.identifier
                            (ClightSemantics.functionType call.function))
                          clightArguments))
                      (.assign (ToClight.localExpr destination.generatedLocal.binding)
                        (.tempVariable fresh.identifier call.function.returnType)),
                      fresh.finalState))
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (grows :
        ∀ {values : List Runtime.Value} {sourceState evaluatedState : Runtime.State}
          {result : Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave call.name values sourceState evaluatedState result →
            (evaluatedState = sourceState ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (evaluatedState, result) =
                sourceState.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
      (runs :
        ∀ {code : Name → Value}
          {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)},
          CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
            P contracts primitives.call →
          ∀ {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
            {result : Runtime.Value},
            CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState true →
            CountsFit room sourceState →
            SourceStateTyped callee.directContext sourceState →
            EvalArgs (Runtime.model primitives) sourceState call.arguments.toList values →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values sourceState evaluatedState
              result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAboveTo (fun _ _ _ => True) (ClosureHeapAnd code extra)
                (ClosureHeapAnd code extra) program runtime projectionIds call.function
                (fun value => GeneratedValueType value declaration.type) 0 0 values sourceState
                evaluatedState result)
      (freshOwned : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (freshTagged : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
      (roomFits : 1 + room < 2 ^ 31)
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts declaration.fvarId owned borrowed room tagged next after) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared
        (.let declaration next) after exits
  /-- A code certified at the tagged locals `kept`, each of them a local of `tagged`
  (`keptTagged`), is certified at `tagged`: the facts of the tagged locals hold of fewer of them,
  so a release of a tagged local can follow. -/
  | forget
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {room : Nat} {tagged shared kept : List FVarId}
      {code : Code .impure}
      (keptTagged : ∀ x ∈ kept, x ∈ tagged)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed room kept shared code
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared code after exits

/-- The original closure rule for applications with only local arguments.
Its argument equation excludes erased slots and preserves every consumed local. -/
theorem ClosureCasesReadyOn.apply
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
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}
    {kinded : List FVarId} {tails : Bool} {spines : List (FVarId × List Nat)}
    {contracts : Name → Option Clight.Function}
    {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest : List FVarId}
    (allowed : applies = true)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (arguments_eq : arguments.toList = consumed.map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ declaration.fvarId.name)
    (spinesFresh : ∀ entry ∈ spines, entry.1.name ≠ declaration.fvarId.name)
    (unshared : shared = [])
    (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
    (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
    (keepsShapes : spines ≠ [] → ApplicationsKeepFrameShapes primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (nextReady :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
        callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) [] room
        tagged []
        next after exits) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies kinded tails spines contracts owned borrowed room tagged shared
      (.let declaration next)
      after exits :=
  ClosureCasesReadyOn.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
    (by simp [arguments_eq])
    (by rw [arguments_eq, List.filter_map]
        exact congrArg _ (List.filter_eq_self.mpr fun _ _ => rfl))
    perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes
    rooms nextReady

/-- `ClosureCasesReadyWith … applies` is `ClosureCasesReadyOn … applies [] false []`: the
certificates with no `cases` on a discriminant of any kind, no self tail call and no spine. -/
abbrev ClosureCasesReadyWith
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
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name) (applies : Bool)
    (owned borrowed : List FVarId) (room : Nat) (tagged shared : List FVarId)
    (code : Code .impure)
    (after : optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
      (fun _ _ _ _ => True)) : Prop :=
  ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
    applies [] false [] (fun _ => none) owned borrowed room tagged shared code after

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {paps : List Name} {applies : Bool}

/-- A body of `ClosureOwnedBodyReady` is certified. -/
theorem ClosureCasesReadyWith.owned
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {code : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
        callee paps owned borrowed room code) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared code :=
  ClosureCasesReadyOn.owned ready rfl

/-- An object `cases` on a tagged local is certified when its arms are. -/
theorem ClosureCasesReadyWith.objectCases
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {discriminant : FVarId} {typeName : Name}
    {resultType : Expr}
    {alternatives : List (Alt .impure)}
    (member : discriminant ∈ tagged)
    (layer : ObjectTagLayer program runtime)
    (discriminantObject :
      (callee.directContext.localType discriminant).any Direct.isObjectType = true)
    (armsJoins :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
    (armsReady :
      ∀ alternative ∈ alternatives,
        ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
          callee paps applies owned borrowed room tagged shared alternative.getCode) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  ClosureCasesReadyOn.objectCases member layer discriminantObject armsJoins armsReady

/-- A decrement of a shared local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.decrementShared
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {objectId : FVarId} {check : Bool} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (member : objectId ∈ shared)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies owned borrowed room tagged (shared.erase objectId) next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared (.dec objectId 1 check false none next) :=
  ClosureCasesReadyOn.decrementShared decrementRefinement header includes member nextReady

/-- A closure application in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.apply
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest : List FVarId}
    (allowed : applies = true)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (bounded : arguments.size ≤ callee.directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes callee.directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (arguments_eq : arguments.toList = consumed.map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (unshared : shared = [])
    (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
    (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (declaration.fvarId :: rest) [] room tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared (.let declaration next) :=
  ClosureCasesReadyOn.apply allowed header value_eq size_eq objectType bounded argumentTypes
    arguments_eq perm fresh outside (fun _ member => nomatch member)
    (fun _ member => nomatch member) unshared keeps keepsUnreached
    (fun nonempty => absurd rfl nonempty) rooms nextReady

/-- A closure application in front of a `cases` on its result is certified when its arms are. -/
theorem ClosureCasesReadyWith.applyCases
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {declaration : LetDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {closure : FVarId}
    {arguments : Array (Arg .impure)} {arity : ClosureApplicationHeaderClight.FixedArity}
    {consumed rest : List FVarId}
    (allowed : applies = true)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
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
    (arguments_eq : arguments.toList.filter (· != .erased) = consumed.map .fvar)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (fresh : ∀ other ∈ rest, other.name ≠ declaration.fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (unshared : shared = [])
    (keeps : CertiLean.Runtime.ApplicationsKeepReady primitives.applyClosure)
    (keepsUnreached : ApplicationsKeepUnreached primitives.applyClosure)
    (rooms : ApplicationsKeepRoom room primitives.applyClosure)
    (returnsConstructors : ApplicationsReturnConstructors primitives.applyClosure)
    (layer : ObjectTagLayer program runtime)
    (resultObject :
      (callee.directContext.localType declaration.fvarId).any Direct.isObjectType = true)
    (armsJoins :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
    (armsReady :
      ∀ alternative ∈ alternatives,
        ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
          callee paps applies (declaration.fvarId :: rest) [] room tagged [] alternative.getCode) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared
      (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩))) :=
  ClosureCasesReadyOn.applyCases allowed header value_eq size_eq objectType bounded argumentTypes
    erasedBox arguments_eq perm fresh outside (fun _ member => nomatch member)
    (fun _ member => nomatch member) unshared keeps keepsUnreached
    (fun nonempty => absurd rfl nonempty) rooms returnsConstructors layer resultObject armsJoins
    armsReady

/-- An increment of an owned or borrowed local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.increment
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (small : count ≤ 0x10000)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (List.replicate count objectId ++ owned) borrowed room tagged shared
        next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed (room + count) tagged shared
      (.inc objectId count check false next) :=
  ClosureCasesReadyOn.increment includes header small source nextReady

/-- A decrement of an owned local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.decrementOwned
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {objectId : FVarId} {check : Bool} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (member : objectId ∈ owned)
    (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
    (unshared : shared = [])
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (owned.erase objectId) [] room tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared (.dec objectId 1 check false none next) :=
  ClosureCasesReadyOn.decrementOwned decrementRefinement header includes member taggedOwned unshared
    nextReady

/-- A field projection in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.projection
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
    (projectionIds_eq :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ declaration.fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ declaration.fvarId.name)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies owned (declaration.fvarId :: borrowed) room tagged shared next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared (.let declaration next) :=
  ClosureCasesReadyOn.projection projectionIds_eq certificate composites_eq valueShape objectType
    source fresh outside (fun _ member => nomatch member) sharedFresh rfl nextReady

/-- A decrement of an owned local with a known number of object fields in front of a certified
body is certified. -/
theorem ClosureCasesReadyWith.decrementOwnedKnown
    {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
    {objectId : FVarId} {check : Bool} {objects : Nat} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (fit : objects < 2 ^ 32)
    (member : objectId ∈ owned)
    (taggedOwned : ∀ x ∈ tagged, x ∈ owned.erase objectId)
    (unshared : shared = [])
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (owned.erase objectId) [] room tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed room tagged shared
      (.dec objectId 1 check false (some objects) next) :=
  ClosureCasesReadyOn.decrementOwnedKnown decrementRefinement header includes fit member taggedOwned
    unshared nextReady

end

/-- `ClosureCasesReady … paps owned borrowed room tagged shared code` is
`ClosureCasesReadyWith … paps false owned borrowed room tagged shared code`: the certificates with
no closure application in front of the `cases` part. -/
abbrev ClosureCasesReady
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
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime) (paps : List Name)
    (owned borrowed : List FVarId) (room : Nat) (tagged shared : List FVarId)
    (code : Code .impure)
    (after : optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
      (fun _ _ _ _ => True)) : Prop :=
  ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee paps
    false owned borrowed room tagged shared code after

/-- The source fact of `ClosureCasesReadyOn.closureCountedRecursiveAt` survives the write of a local
`fvarId` that is none of `owned`, `tagged`, `kinded`, `shared` and the locals of `spines` (`fresh`,
`outside`, `kindedOutside`, `sharedFresh`, `spinesOutside`) with a value that names no heap object
(`scalar`): the write keeps the heap and the reads of those locals (`OwnedLocalsReady.write`,
`CountsFit.write`, `ObjectTagDiscriminant.of_heap_eq`, `SharedValues.of_heap_eq`,
`TaggedApart.write`, `KindedBounded.write`, `LiveSpines.write`). -/
theorem ClosureCasesReadyOn.write_fact {owned borrowed tagged shared kinded : List FVarId}
    {room : Nat} {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} {fvarId : FVarId} {written : CertiLean.Runtime.Value}
    (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ fvarId.name)
    (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ fvarId.name)
    (scalar : ∀ address, written ≠ .heap address)
    (holds :
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
          CountsFit room source) ∧
        (∀ x ∈ tagged, ∀ value, source.read x = some value →
          ObjectTagDiscriminant source value) ∧
        CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
        (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
        LiveSpines spines owned borrowed source) :
    (CertiLean.Runtime.OwnedLocalsReady owned borrowed (source.write fvarId written)
          closures ∧
        CountsFit room (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart owned tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LiveSpines spines owned borrowed (source.write fvarId written) := by
  have heap_eq := CertiLean.Runtime.State.write_heap source fvarId written
  refine ⟨⟨holds.1.1.write fresh scalar, holds.1.2.write _ _⟩,
    fun x member value valueRead => ?_, ?_, fun allowed => ?_,
    holds.2.2.2.2.1.write kindedOutside,
    holds.2.2.2.2.2.write fun _ _ member => spinesOutside _ member⟩
  · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member)] at valueRead
    exact (holds.2.1 x member value valueRead).of_heap_eq heap_eq
  · rw [CertiLean.Runtime.State.filterMap_read_write sharedFresh]
    exact holds.2.2.1.of_heap_eq heap_eq
  · exact (holds.2.2.2.1 allowed).write outside fun address member => by
      rwa [CertiLean.Runtime.State.filterMap_read_write fresh] at member

/-- The source fact of `ClosureCasesReadyOn.closureCountedRecursiveAt` at `fvarId :: owned` after
the write of a local `fvarId` as in `ClosureCasesReadyOn.write_fact`: a value that names no heap
object joins the owned locals (`OwnedLocalsReady.cons_unnamed`, `TaggedApart.writeOwned`), and
`fvarId` is none of the locals of `spines`. -/
theorem ClosureCasesReadyOn.writeOwned_fact {owned borrowed tagged shared kinded : List FVarId}
    {room : Nat} {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} {fvarId : FVarId} {written : CertiLean.Runtime.Value}
    (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ fvarId.name)
    (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ fvarId.name)
    (scalar : ∀ address, written ≠ .heap address)
    (holds :
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
          CountsFit room source) ∧
        (∀ x ∈ tagged, ∀ value, source.read x = some value →
          ObjectTagDiscriminant source value) ∧
        CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
        (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
        LiveSpines spines owned borrowed source) :
    (CertiLean.Runtime.OwnedLocalsReady (fvarId :: owned) borrowed
          (source.write fvarId written) closures ∧
        CountsFit room (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart (fvarId :: owned) tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LiveSpines spines (fvarId :: owned) borrowed (source.write fvarId written) := by
  have kept := ClosureCasesReadyOn.write_fact fresh outside kindedOutside sharedFresh
    spinesOutside scalar holds
  refine ⟨⟨kept.1.1.cons_unnamed (CertiLean.Runtime.State.read_write_self _ _ _) scalar,
      kept.1.2⟩, kept.2.1, kept.2.2.1,
    fun allowed => (holds.2.2.2.1 allowed).writeOwned scalar fresh outside, kept.2.2.2.2.1,
    fun x indices member live => kept.2.2.2.2.2 x indices member ?_⟩
  rcases live with live | live
  · rcases List.mem_cons.mp live with same | live
    · exact absurd (congrArg FVarId.name same) (spinesOutside _ member)
    · exact .inl live
  · exact .inr live

/-- A closed call of `P` of a name that no declaration of `P` has (`undeclared`) is a primitive
step: the body branch of `Source.closedCall_cases` names a declaration of `P`. -/
theorem _root_.CertiLean.Source.closedCall_prim_of_undeclared {rt : RuntimeModel}
    {P : List (Decl .impure)} {prim : Source.CallRel rt} {enter : rt.State → rt.State}
    {leave : rt.State → rt.State → rt.State} {name : Name} {arguments : List rt.Value}
    {state finalState : rt.State} {result : rt.Value}
    (call : Source.closedCall P prim enter leave name arguments state finalState result)
    (undeclared : ∀ d ∈ P, d.name ≠ name) : prim name arguments state finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, member, named, -⟩
  · exact primitive
  · exact absurd named (undeclared d member)

namespace ClosureCasesReady

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value}
  (checkedProgramInput : program.input = certified.program)
  {R : Source.CallRel (Runtime.model primitives)}
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
  (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
  (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
  (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
  (resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject)

include checkedProgramInput closed refined entries applications resultsObjects

/-- Source facts of a closure body, kept separately from its temporary borrow links. -/
private def prefixFacts (applies closures : Bool) (kinded : List FVarId)
    (spines : List (FVarId × List Nat)) (tagged shared owned borrowed : List FVarId)
    (room : Nat) (source : Runtime.State) : Prop :=
  (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧ CountsFit room source) ∧
    (∀ x ∈ tagged, ∀ value, source.read x = some value → ObjectTagDiscriminant source value) ∧
    CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
    (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
    LiveSpines spines owned borrowed source

omit closed refined entries applications in
/-- Simulate each path step with the extra reachability facts. At the end the ordinary
continuation needs only the owned and borrowed lists. -/
private theorem runPrefix
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {owned borrowed tagged shared kinded finalOwned finalBorrowed : List FVarId}
    {room finalRoom : Nat} {body final : Code .impure}
    {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {links : List (FVarId × FVarId)}
    (path :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final owned borrowed room links body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (finish : ∀ {closures : Bool},
      ReturnTypeReadiness.CodeReady callee.directContext returnType final →
      (closures = true → shared = []) →
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (prefixFacts applies closures kinded spines tagged shared finalOwned finalBorrowed finalRoom)
      extra final) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source => prefixFacts applies closures kinded spines tagged shared owned borrowed room
        source ∧ BorrowedFrom links source)
      extra body := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  induction path generalizing closures with
  | done =>
      intro rv ra rb lu _ _ _ _ _ located counts holds
      exact finish returnsReady sharedClosures rv ra rb lu located counts holds.1
  | @applyErased owned borrowed room links declaration next closure arguments arity consumed
      rest
      allowed header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh
      outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes rooms valid _
      nextRecursive =>
      subst unshared
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program runtime projectionIds
            callee.directContext targetLocals (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
        closureApplicationArgumentsSetups checkedProgramInput compatibility
          functionAllocation argumentTypes erasedBox
      exact
        ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
          objectType (by cases next <;> simp [Direct.isTailCall, value_eq])
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              runtime arity header (temps := temps) (memory := memory) functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applicationsWith resultsObjects
          (fact := (fun source =>
            prefixFacts applies closures kinded spines tagged [] owned
              borrowed room source ∧ BorrowedFrom links source))
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: rest) (links.map Prod.fst) source true ∧
                (CountsFit 0 source → CountsFit room source)) ∧
              TaggedApart (declaration.fvarId :: rest) tagged source ∧ KindedBounded kinded source ∧
              LiveSpines spines (declaration.fvarId :: rest) (links.map Prod.fst) source)
          (fun ⟨holds, loans⟩ _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            -- Keep the erased slots in the call while consuming only the locals.
            obtain ⟨_, reads, erased⟩ := evaluation.perm_erased arguments_eq
            have ready := holds.1.1.closures_true
            have kept := (applicationsWith _ _ _ _ _ applied).1
            obtain ⟨after, shapes⟩ := loans.applyClosure_erased ready holds.2.2.2.2.2 keeps keepsShapes
              perm read reads erased applied kept fresh spinesFresh valid
            exact ⟨⟨after,
              fun fits => (rooms applied holds.1.2 (fits.of_heap_eq rfl)).write _ _⟩,
              TaggedApart.applyClosure_erased keepsUnreached ready perm read reads erased applied kept fresh
                outside (holds.2.2.2.1 allowed),
              (holds.2.2.2.2.1.of_reads kept).write kindedOutside,
              shapes⟩)
          preserves letAssigns
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located counts holds
            exact
              nextRecursive (closures := true) returnsReady.letDecl_next (fun _ => rfl)
                reservedValid rootAvoids rootBelow localsUnreserved located counts
                ⟨⟨⟨holds.1.1, holds.1.2 (CountsFit.of_countsReady counts)⟩,
                  fun x member value read => (holds.2.1 x member value read).1,
                  by intro _ member; simp at member, fun _ => holds.2.1, holds.2.2⟩, fun _ h => nomatch h⟩)
          reservedValid rootAvoids rootBelow localsUnreserved located
  | @increment owned borrowed room links objectId count check next includes header small
      incremented _ nextRecursive =>
      exact
        ClosureCountedRecursiveWith.incZero (certified := certified)
          (primitives := { primitives with call := R }) includes checkedProgramInput header
          directTarget callee.functionNames
          (fact := (fun source =>
            prefixFacts applies closures kinded spines tagged shared owned
              borrowed (room + count) source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            prefixFacts applies closures kinded spines tagged shared (List.replicate count objectId ++ owned)
              borrowed room source ∧ BorrowedFrom links source))
          small
          (fun {sourceState _ value} ⟨holds, loans⟩ read step => by
            have reads := funext (CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step)
            have fits : ∀ address object references, value = .heap address →
                sourceState.heap address = some object →
                  object.header.references = .singleThreaded references →
                    references + count < 2 ^ 31 := by
              intro address object _ _ lookup counted
              have fits := holds.1.2.mono (Nat.le_add_left count room) address object lookup
              rw [counted] at fits
              exact fits
            have ready := holds.1.1.increment incremented read fits step
            refine ⟨?_, loans.increment step ready.2.2.1⟩
            refine ⟨⟨ready, holds.1.2.increment step⟩,
              fun x member value valueRead => ?_, ?_, fun allowed =>
                TaggedApart.increment holds.1.1 incremented step (holds.2.2.2.1 allowed),
              holds.2.2.2.2.1.of_reads fun x => congrFun reads x,
              holds.2.2.2.2.2.increment incremented step⟩
            · rw [reads] at valueRead
              exact ObjectTagDiscriminant.increment step (holds.2.1 x member value valueRead)
            · rw [reads]
              exact holds.2.2.1.increment fits step)
          increments
          (nextRecursive returnsReady.increment_next sharedClosures)
  | @decrementOwned owned borrowed room links objectId check next decrementRefinement
      header includes member taggedOwned unshared valid _ nextRecursive =>
      subst unshared
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := (fun source =>
            prefixFacts applies closures kinded spines tagged [] owned
              borrowed room source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            prefixFacts applies closures kinded spines tagged [] (owned.erase objectId)
              (links.map Prod.fst) room source ∧ BorrowedFrom links source))
          (fun holds => DecrementReady.of_ownedLocalsReady holds.1.1.1 member)
          (fun ⟨holds, loans⟩ read decrement => by
            obtain ⟨after, shapes, kept⟩ :=
              loans.release holds.1.1 holds.2.2.2.2.2 member read decrement.release_of_unknown valid
            refine ⟨?_, kept⟩
            exact ⟨⟨after, holds.1.2.decrement decrement⟩,
              fun x xMember value valueRead =>
                have earlier := (decrement.preserves_read x).symm.trans valueRead
                ObjectTagDiscriminant.decrementOwned holds.1.1 member read decrement
                  (taggedOwned x xMember) earlier (holds.2.1 x xMember value earlier),
              by intro _ member; simp at member, fun allowed =>
                TaggedApart.decrement holds.1.1 member read decrement (holds.2.2.2.1 allowed),
              holds.2.2.2.2.1.of_reads decrement.preserves_read, shapes⟩)
          decrements releases preserves
          (nextRecursive returnsReady.decrement_next (fun _ => rfl))
  | @decrementOwnedKnown owned borrowed room links objectId check objects next
      decrementRefinement header includes fit member taggedOwned unshared valid _ nextRecursive =>
      subst unshared
      exact
        ClosureCountedRecursiveWith.decKnownCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          directTarget callee.functionNames
          (fact := (fun source =>
            prefixFacts applies closures kinded spines tagged [] owned
              borrowed room source ∧ BorrowedFrom links source))
          (nextFact := (fun source =>
            prefixFacts applies closures kinded spines tagged [] (owned.erase objectId)
              (links.map Prod.fst) room source ∧ BorrowedFrom links source))
          fit (fun holds read => holds.1.1.1.1.releaseReady member read)
          (fun ⟨holds, loans⟩ read decrement => by
            obtain ⟨_, release⟩ :=
              decrement.exists_release_of_known
                (fun _ equal => holds.1.1.1.releaseReady member (by rw [← equal]; exact read))
                holds.1.1.2.1
            obtain ⟨after, shapes, kept⟩ :=
              loans.release holds.1.1 holds.2.2.2.2.2 member read release valid
            refine ⟨?_, kept⟩
            exact ⟨⟨after, holds.1.2.release release⟩,
                fun x xMember value valueRead =>
                  have earlier := (release.preserves_read x).symm.trans valueRead
                  ObjectTagDiscriminant.release holds.1.1 member read release
                    (taggedOwned x xMember) earlier (holds.2.1 x xMember value earlier),
                by intro _ member; simp at member, fun allowed =>
                  (holds.2.2.2.1 allowed).release holds.1.1 member read release,
                holds.2.2.2.2.1.of_reads release.preserves_read,
                shapes⟩)
          decrements releases erases frees preserves
          (nextRecursive returnsReady.decrement_next (fun _ => rfl))
  | @projection owned borrowed room links newLinks declaration next index objectId
      projectionIds_eq certificate composites_eq valueShape objectType projected fresh outside
      kindedOutside sharedFresh spinesPass track _ nextRecursive =>
      subst projectionIds_eq
      exact
        ClosureCountedRecursiveWith.projectionLet certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fun {sourceState object result} ⟨holds, loans⟩ read projection => by
            refine ⟨?_, loans.projection holds.1.1.2.2.1 read projection track⟩
            have heap_eq :=
              CertiLean.Runtime.State.write_heap sourceState declaration.fvarId result
            refine ⟨⟨holds.1.1.projection projected read projection fresh, holds.1.2.write _ _⟩,
              fun x member value valueRead => ?_, ?_, fun allowed => ?_,
              holds.2.2.2.2.1.write kindedOutside,
              holds.2.2.2.2.2.projection projected read projection
                (spinesProjected_sound spinesPass)⟩
            · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x member)]
                at valueRead
              exact (holds.2.1 x member value valueRead).of_heap_eq heap_eq
            · rw [CertiLean.Runtime.State.filterMap_read_write sharedFresh]
              exact holds.2.2.1.of_heap_eq heap_eq
            · exact (holds.2.2.2.1 allowed).write outside fun address member => by
                rwa [CertiLean.Runtime.State.filterMap_read_write fresh] at member)
          letAssigns (nextRecursive returnsReady.letDecl_next sharedClosures)

omit closed refined entries applications in
/--
**The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises and every result relation.**

For every call relation `R` and closure primitive whose results are objects (`resultsObjects`), at
the entry locals `targetLocals` of `callee.lowered.function` (`allocated`, so no local shadows
`lean_obj_tag`), every body certified by `ClosureCasesReadyOn … paps applies kinded owned borrowed
room tagged shared` whose returns have the representation of `returnType` has a
`ClosureCountedRecursiveWith` simulation over the primitives with calls `R` at the result relation
`relation` of the call continuation framed at `returnType`, at `code`, headroom 0, the fact of
`ClosureCasesReadyWith.closureCountedRecursive` with the bound of the locals of `kinded`
(`KindedBounded`) and the further entry premises `extra`, at every `closures` that is `false` when
`shared` is not empty (`sharedClosures`), when the closure applications of the certificate keep the
members of `extra` (`applicationsWith`, the contract `CountedApplicationsRefineWith` at `extra`) and
every member of `extra` survives target-only activity that preserves every existing block
(`preserves`), count writes (`decrements`), releases (`releases`), the erasure of a live source
object (`erases`), the free of a block that no live source object embeds into (`frees`), a source
increment and its target effect (`increments`) and a `let` run as a call with the assignment of a
local block (`letAssigns`), and some member of `extra` gives `OtherHeaders` when `kinded` is not
empty (`others`), when, if `tails` is `false`, the bodies of `ClosureOwnedBodyReady` at the Nat
call map `contracts` have such a simulation at the fact of
`ClosureOwnedBodyReady.closureCountedRecursiveWith` and the further entry premises `extra` (`leaf`)
and every `return` of a local with the representation of `returnType` has one at every fact
(`returns`). No premise reads the calls of `R`: only `leaf` does. By induction on the certificate:
`leaf` at the weaker fact (with
`OwnedLocalsReady.closures_true`); `returns` at a `return`; for a `cases`
`ClosureCountedRecursiveWith.objectTag` over the arms, whose callee `lean_obj_tag` returns the tag
of a constructor value (`ObjectTagCalleeRuns.of_shape`); for a decrement of a shared local
`ClosureCountedRecursiveWith.decCall`, whose decrement is not final
(`DecrementReady.of_sharedValues`) and keeps the fact (`SharedValues.decrement`,
`CountsFit.decrement`, `ObjectTagDiscriminant.of_constructors`, `TaggedApart.decrementShared`), at
`closures := false` since `shared` is not empty there; for a closure application
`ClosureCountedRecursiveWith.closureApplicationLet`, whose application keeps the owned locals ready
(`OwnedLocalsReady.applyClosure`), the room (`ApplicationsKeepRoom`) and the tagged locals apart
(`TaggedApart.applyClosure`), so each of them still holds a constructor value, with the code after
it at `closures := true`; for a closure application in front of a `cases` on its result the same,
with the fact that the result is a constructor value (`ApplicationsReturnConstructors`), then
`ClosureCountedRecursiveWith.objectTag` over the arms; for an increment
`ClosureCountedRecursiveWith.incZero`, whose increment keeps the fact at the new owned copies and
the smaller room (`OwnedLocalsReady.increment`, `CountsFit.increment`,
`ObjectTagDiscriminant.increment`, `SharedValues.increment`, `TaggedApart.increment`); for a
decrement of an owned local `ClosureCountedRecursiveWith.decCall` at the owned locals ready
(`DecrementReady.of_ownedLocalsReady`), which leaves the other owned locals ready
(`OwnedLocalsReady.release`), keeps the constructor values of `tagged`
(`ObjectTagDiscriminant.decrementOwned`) and keeps them apart from the owned locals
(`TaggedApart.decrement`); for a field projection `ClosureCountedRecursiveWith.projectionLet`, whose
write of the new borrowed local keeps the fact (`OwnedLocalsReady.projection`, `CountsFit.write`,
and the reads of `owned`, `tagged` and `shared`, which the write leaves as they were, on the same
heap: `ObjectTagDiscriminant.of_heap_eq`, `SharedValues.of_heap_eq`, `TaggedApart.write`); for a
decrement of an owned local with a known number of object fields
`ClosureCountedRecursiveWith.decKnownCall`, whose release is ready (`ReleaseReady` of the owned
locals) and is a release of the object (`ReferenceDecrement.exists_release_of_known`), which keeps
the fact as the decrement of an owned local does (`OwnedLocalsReady.release`, `CountsFit.release`,
`ObjectTagDiscriminant.release`, `TaggedApart.release`); for a `cases` on a live local of `kinded`
`ClosureCountedRecursiveWith.objectTagOthers` over the arms, whose discriminant is one of any kind
(`ObjectHeaderDiscriminant.of_kinded`); for a `cases` on a live local of `spines`
`ClosureCountedRecursiveWith.objectTag` over the arms, whose discriminant is a constructor value
(`LiveSpines.objectTag`). Every step keeps `KindedBounded`: it keeps the values of the
locals (`KindedBounded.of_reads`) or writes a local outside `kinded` (`KindedBounded.write`). For
`let y := unbox x` `LocatedEntryRelation.countedUnboxLetRecursiveWith`, whose write of a scalar
keeps the fact (`ClosureCasesReadyOn.write_fact`); for a scalar literal
`LocatedEntryRelation.scalarLiteralLetSimulation`, whose assignment of the destination local keeps
the counts (`CountsReady.assignLocation`), the closure blocks
(`EmbeddedClosureHeapRelation.transportAssign`) and the members of `extra` (`letAssigns`), and whose
write keeps the fact (`ClosureCasesReadyOn.write_fact`); for a `cases` on a `uint8` local
`LocatedEntryRelation.scalarIfSimulation` or `LocatedEntryRelation.scalarSwitchSimulation` over
the arms on the same state; for a self tail call
`GeneratedCallee.selfTailLetWith` at the restart of the call at `_start` at the entry premises of
the conclusion (`restarts`, `SelfTailRestartWith`), which only `tails = true` asks for; for a
contract call `let`, which only a function of `contracts` asks for,
`LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering`, whose calls of `R` outside `P` are
calls of the contract primitives (`contractCalls`, first part) that keep the state and return no
heap reference (`ContractLet.pure`), so the write keeps the fact
(`ClosureCasesReadyOn.write_fact`), and whose typed calls of the contract primitives run their C
functions from the worlds of `CountsReady 0` and the closure blocks with `extra`
(`contractCalls`, second part), which the final relation of the caller's frame and the store of
the result keep (`EmbeddedClosureHeapRelation.transportAssign`, `letAssigns`). Every step
keeps `LiveSpines spines` (`LiveSpines.of_reads`, `LiveSpines.of_constructors`, `LiveSpines.write`,
`LiveSpines.projection`, `LiveSpines.increment`, `LiveSpines.release`,
`LiveSpines.applyClosure_erased`). For a call `let` of a function of `contracts` whose result is
held across the code after it, `ClosureBigCasesReadyOn.natLetRecursiveWith` at the weaker fact of
the owned locals at `closures := true`, the room and `tagged`, whose calls of `R` are calls of the
primitives (`contractCalls`, first part) and so closed calls, and whose bodies after the closure
applications are `leaf`. For fewer tagged locals, the simulation of the code at them, from the
same fact restricted to them.
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveExits
    {exits : Bool}
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared kinded : List FVarId}
    {applies closures tails : Bool} {contracts : Name → Option Clight.Function}
    {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared body after exits)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (leaf :
      tails = false →
        ∀ {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
              callee paps owned borrowed room body after contracts →
            ReturnTypeReadiness.CodeReady callee.directContext returnType body →
            ClosureCountedRecursiveWith program runtime { primitives with call := R }
              projectionIds callee.directContext callee.lowered functionContinuation
              executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
              (.returned result bodyState)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation))
              code 0
              (fun source =>
                CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                  CountsFit room source)
              extra body)
    (returns :
      ∀ (fvarId : FVarId) {fact : Runtime.State → Prop}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ReturnTypeReadiness.ReturnReady callee.directContext returnType fvarId →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 fact extra (.return fvarId))
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit room source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation)))
    (contractCalls :
      (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ d ∈ P, d.name ≠ name) → ∀ function, contracts name = some function →
            primitives.call name arguments state finalState result) ∧
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call := by
      exact ⟨(fun _ _ _ _ _ _ _ _ mapped => nomatch mapped),
        fun _ _ _ _ _ _ _ mapped => nomatch mapped⟩)
    (tailExtra : exits = true → extra = [] := by
      first | exact fun _ => rfl | exact fun h => nomatch h) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit room source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines spines owned borrowed source)
      extra body := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have through :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {owned borrowed tagged shared finalOwned finalBorrowed : List FVarId}
        {room finalRoom : Nat} {body final : Code .impure} {closures : Bool},
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed finalRoom final owned borrowed room [] body →
        ReturnTypeReadiness.CodeReady callee.directContext returnType body →
        (closures = true → shared = []) →
        (∀ {closures : Bool}, ReturnTypeReadiness.CodeReady callee.directContext returnType final →
          (closures = true → shared = []) →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
            rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0
            (prefixFacts applies closures kinded spines tagged shared finalOwned finalBorrowed
              finalRoom) extra final) →
        ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
          callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
          rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
          (FramedResultRelation reserved rootMemory returnType
            (relation executionContinuation.callContinuation))
          code 0
          (prefixFacts applies closures kinded spines tagged shared owned borrowed room)
          extra body := by
    intro ec _ _ _ _ _ _ _ _ _ _ _ path rr sc finish rv ra rb lu _ _ _ _ _ located counts holds
    exact runPrefix checkedProgramInput resultsObjects baseContext_eq path rr sc applicationsWith
      preserves decrements releases erases frees increments letAssigns
      (relation := relation) (executionContinuation := ec) finish rv ra rb lu located counts
      ⟨holds, fun _ h => nomatch h⟩
  induction ready generalizing executionContinuation closures with
  | retain path _ nextRecursive =>
      exact through path returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | owned ready untailed =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact leaf untailed ready returnsReady reservedValid rootAvoids rootBelow localsUnreserved
        located counts ⟨holds.1.1.closures_true, holds.1.2⟩ closureBlocks
  | objectCases member layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType
        (.of_shape slice fun _ value holds read => holds.2.1 _ member value read) preserves
        armsJoins (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @decrementShared _ _ owned borrowed room tagged shared objectId check next decrementRefinement
      header includes member _ nextRecursive =>
      obtain rfl : closures = false := Bool.eq_false_iff.mpr fun isTrue => by
        rw [sharedClosures isTrue] at member
        nomatch member
      exact
        ClosureCountedRecursiveWith.decCall (certified := certified)
          (primitives := { primitives with call := R }) includes
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput header
          callee.functionNames
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LiveSpines spines owned borrowed source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source ∧ CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues ((shared.erase objectId).filterMap source.read)
                source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LiveSpines spines owned borrowed source)
          (fun holds => DecrementReady.of_sharedValues holds.2.2.1 member)
          (fun holds read decrement => by
            obtain ⟨ownedReady, sharedReady, kept⟩ :=
              CertiLean.Runtime.SharedValues.decrement holds.1.1 holds.2.2.1 member read
                decrement
            exact ⟨⟨ownedReady, holds.1.2.decrement decrement⟩,
              fun x xMember value valueRead =>
                ObjectTagDiscriminant.of_constructors kept
                  (holds.2.1 x xMember value ((decrement.preserves_read x).symm.trans valueRead)),
              sharedReady, fun allowed =>
                TaggedApart.decrementShared holds.1.1 holds.2.2.1 member read decrement
                  (holds.2.2.2.1 allowed), holds.2.2.2.2.1.of_reads decrement.preserves_read,
                holds.2.2.2.2.2.of_constructors kept decrement.preserves_read⟩)
          decrements releases preserves
          (nextRecursive (closures := false) returnsReady.decrement_next
            (fun freed => nomatch freed) leaf tailExtra)
  | @applyErased _ _ owned borrowed room tagged shared declaration next closure arguments arity consumed
      rest
      allowed header value_eq size_eq objectType bounded argumentTypes erasedBox arguments_eq perm fresh
      outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes rooms _
      nextRecursive =>
      subst unshared
      exact through (.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
        erasedBox arguments_eq perm fresh outside kindedOutside spinesFresh rfl keeps keepsUnreached
        (fun need => keepsShapes (need.resolve_right fun h => h rfl)) rooms
        (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | @applyCases _ _ owned borrowed room tagged shared declaration typeName resultType alternatives
      closure arguments arity consumed rest allowed header value_eq size_eq objectType bounded
      argumentTypes erasedBox arguments_eq perm fresh outside kindedOutside spinesFresh unshared
      keeps keepsUnreached keepsShapes rooms returnsConstructors layer resultObject armsJoins _
        armsRecursive =>
      subst unshared
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, resultLookup, resultObjectType⟩ := (Option.any_eq_true ..).mp resultObject
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      have functionAllocation := located.entry.invariant.localEntry.functionAllocation
      have argumentsSetup :
          CallArgumentsSetups { primitives with call := R } program
            (IsScalarRuntimeLayer.extend base) projectionIds callee.directContext targetLocals
            (.fvar closure :: arguments.toList)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :=
        closureApplicationArgumentsSetups checkedProgramInput compatibility
          functionAllocation argumentTypes erasedBox
      refine
        ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq
          objectType rfl
          (fun temps memory =>
            Closure.applicationTarget_of_function_entry certified program checkedProgramInput
              (IsScalarRuntimeLayer.extend base) arity header (temps := temps) (memory := memory)
              functionAllocation
              (callee.functionNames.runtimeIdentifierAbsent _ header.identifier
                (ClosureApplicationFunctionNames.fixedGeneratedNameSeparation _ arity)
                header.identifier_eq))
          argumentsSetup bounded argumentTypes applicationsWith resultsObjects
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (([] : List FVarId).filterMap source.read)
                source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LiveSpines spines owned borrowed source)
          (nextFact := fun source =>
            ((CertiLean.Runtime.OwnedLocalsReady (declaration.fvarId :: rest) [] source true ∧
                (CountsFit 0 source → CountsFit room source)) ∧
              TaggedApart (declaration.fvarId :: rest) tagged source ∧
                KindedBounded kinded source ∧ LiveSpines spines (declaration.fvarId :: rest) []
                  source) ∧
              ∀ value, source.read declaration.fvarId = some value →
                ObjectTagDiscriminant source value)
          (fun holds _ step => by
            rw [value_eq] at step
            obtain ⟨closureValue, values, read, evaluation, applied⟩ := step.closureApply_inv
            obtain ⟨erasedValues, reads, erased⟩ := evaluation.perm_erased arguments_eq
            have ready := holds.1.1.closures_true
            have kept := (applicationsWith _ _ _ _ _ applied).1
            refine ⟨⟨⟨CertiLean.Runtime.OwnedLocalsReady.applyClosure_erased keeps ready perm read
                reads erased applied kept fresh,
              fun fits => (rooms applied holds.1.2 (fits.of_heap_eq rfl)).write _ _⟩,
              TaggedApart.applyClosure_erased keepsUnreached ready perm read reads erased applied
                kept fresh outside (holds.2.2.2.1 allowed),
              (holds.2.2.2.2.1.of_reads kept).write kindedOutside,
              (Classical.byCases
                (fun empty : spines = [] => fun _ _ member => by simp [empty] at member)
                fun nonempty => LiveSpines.applyClosure_erased  (keepsShapes nonempty) ready
                  perm read reads erased applied kept (fun _ _ member => spinesFresh _ member)
                  holds.2.2.2.2.2)⟩, fun _ written => ?_⟩
            rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at written
            cases written
            exact (returnsConstructors applied).of_heap_eq (by rfl))
          preserves letAssigns ?_ reservedValid rootAvoids rootBelow localsUnreserved located
      refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
        compatibility objectTagAbsent resultLookup resultObjectType
        (.of_shape slice fun _ value holds read => holds.2 value read) preserves armsJoins
        (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.letDecl_next.alternative member)
          (fun _ => rfl) leaf tailExtra (executionContinuation := armContinuation) (closures := true)
      rw [armCall] at arm
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact arm reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨⟨holds.1.1.1, holds.1.1.2 (CountsFit.of_countsReady counts)⟩,
          fun x member value read => (holds.1.2.1 x member value read).1,
          by intro _ member; simp at member, fun _ => holds.1.2.1, holds.1.2.2⟩
  | @increment _ _ owned borrowed room tagged shared objectId count check next includes header small
      incremented _ nextRecursive =>
      exact through (.increment includes header small incremented .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | @decrementOwned _ _ owned borrowed room tagged shared objectId check next decrementRefinement
      header includes member taggedOwned unshared _ nextRecursive =>
      subst unshared
      exact through (.decrementOwned decrementRefinement header includes member taggedOwned
        rfl (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | @projection _ _ owned borrowed room tagged shared declaration next index objectId
      projectionIds_eq certificate composites_eq valueShape objectType projected fresh outside
      kindedOutside sharedFresh spinesPass _ nextRecursive =>
      exact through (.projection (newLinks := []) projectionIds_eq certificate composites_eq
        valueShape objectType projected fresh outside kindedOutside sharedFresh spinesPass
        (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | @decrementOwnedKnown _ _ owned borrowed room tagged shared objectId check objects next
      decrementRefinement header includes fit member taggedOwned unshared _ nextRecursive =>
      subst unshared
      exact through (.decrementOwnedKnown decrementRefinement header includes fit member
        taggedOwned rfl (fun _ h => nomatch h) .done) returnsReady sharedClosures
        (fun ready shared => nextRecursive ready shared leaf tailExtra)
  | objectCasesKinded member live layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨premise, premiseMember, premiseOthers⟩ := others (List.ne_nil_of_mem member)
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      refine ClosureCountedRecursiveWith.objectTagOthers slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType premiseMember premiseOthers
        (fun _ _ holds read =>
          ObjectHeaderDiscriminant.of_kinded holds.1.1 holds.2.2.2.2.1 member live read)
        preserves armsJoins (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @unbox _ _ owned borrowed room tagged shared declaration next valueId type surface
      destinationClightType projectionIds_eq certificate boxingRefinement scalar valueShape
      declarationType fresh outside kindedOutside sharedFresh spinesOutside _ nextRecursive =>
      subst projectionIds_eq
      refine ClosureCountedRecursiveWith.iff_bundled.mpr
        (LocatedEntryRelation.countedUnboxLetRecursiveWith certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ scalar valueShape declarationType
          (fun {sourceState result} holds step => ?_)
          (fun located outcome preservation held =>
            ⟨EmbeddedClosureHeapRelation.afterHeapKeepingCall located.entry.invariant.state
                held.1 outcome preservation,
              fun premise member =>
                letAssigns premise member outcome.initialRelation.runtime
                  outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
                  outcome.destinationLookup outcome.assignment (held.2 premise member)⟩)
          (ClosureCountedRecursiveWith.iff_bundled.mp
            (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra)))
      rw [valueShape] at step
      exact ClosureCasesReadyOn.write_fact fresh outside kindedOutside sharedFresh spinesOutside
        (CertiLean.Runtime.unboxLet_unnamed (primitives := { primitives with call := R })
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ step).2 holds
  | scalarIf discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held => ?_
      intro sourceTyped rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType armsJoins
        located sourceTyped execution fun alternative member _ armLocated armExecution =>
          withEntryPremises_iff.mp
            (armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra
              reservedValid rootAvoids rootBelow localsUnreserved armLocated)
            held sourceTyped rootExtension rootFrame armExecution
  | scalarSwitch discriminantType route armsJoins _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      exact
        LocatedEntryRelation.scalarSwitchSimulation located route discriminantType rfl sourceTyped
          execution fun {_ armContinuation armTail _ _} selection armJoins armLocated armExecution
            armReturn => by
          obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
          obtain ⟨surfaceJoins, initialState, _, emission, lowering⟩ := armJoins
          cases Except.ok.inj (emission.symm.trans (armsJoins alternative member))
          rw [ToClight.lowerStatements] at lowering
          cases congrArg Prod.fst
            (Except.ok.inj (show Except.ok ([], initialState) = _ from lowering))
          rw [← armReturn]
          exact
            withEntryPremises_iff.mp
              (armsRecursive alternative member (returnsReady.alternative member) sharedClosures
                leaf tailExtra reservedValid rootAvoids rootBelow localsUnreserved armLocated)
              held sourceTyped rootExtension rootFrame armExecution
  | @selfTail _ _ owned borrowed room tagged shared declaration next allowed site header passed
      moved =>
      unfold ClosureCountedRecursiveWith
      exact callee.selfTailLetWith checkedProgramInput baseContext_eq site header
        (restarts allowed site passed moved)
  | @constructorOwned _ _ owned borrowed room declaration next allowed info arguments consumed
      rest includes setterHeader valueShape reference arguments_eq perm fresh spinesFresh noKinds
      roomFits _ nextRecursive =>
      -- The new object owns the moved fields. All earlier spine objects lie below the fresh
      -- address and the destination write touches none of the tracked names.
      have empty := tailExtra allowed
      subst extra
      refine LocatedEntryRelation.closureConstructorLetRecursive (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration) includes checkedProgramInput directContext_eq
        callee.functionNames setterHeader valueShape reference (by decide) ?_
        (nextRecursive (closures := closures) returnsReady.letDecl_next (fun _ => rfl) leaf tailExtra)
      intro state evaluatedState value holds evaluation
      rw [valueShape] at evaluation
      obtain ⟨values, argumentsEvaluation, allocation⟩ :=
        (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
      rw [arguments_eq] at argumentsEvaluation
      have values_eq := EvalArgs.filterMap_read argumentsEvaluation
      have allocated := CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference
        allocation
      have eqState : (state.allocateConstructor info values).1 = evaluatedState :=
        congrArg Prod.fst allocated
      have eqVal : (state.allocateConstructor info values).2 = value :=
        congrArg Prod.snd allocated
      subst evaluatedState value
      have moved := (holds.1.1.perm perm).allocateConstructor (info := info) values_eq.symm fresh
      refine ⟨⟨moved, (holds.1.2.allocateConstructor roomFits info values).write _ _⟩,
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        by rw [noKinds]; exact KindedBounded.nil, ?_⟩
      have kept := LiveSpines.of_constructors (later := (state.allocateConstructor info values).1)
        (fun a obj lookup _ => by
          change (state.heap.insert state.next
            (CertiLean.Runtime.HeapObject.initialConstructor info values)) a = some obj
          rw [CertiLean.Runtime.Heap.insert_other _ _ _ _
            (Nat.ne_of_lt (holds.1.1.2.1 _ _ lookup))]
          exact lookup)
        (CertiLean.Runtime.State.read_allocateConstructor state info values) holds.2.2.2.2.2
      have written := kept.write (fvarId := declaration.fvarId)
        (value := (state.allocateConstructor info values).2)
        (fun x indices m => spinesFresh (x, indices) m)
      intro x indices member live v read
      refine written x indices member ?_ v read
      rcases live with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact (spinesFresh (_, _) member rfl).elim
        · exact Or.inl (perm.symm.subset (List.mem_append_right _ h))
      · exact Or.inr h
  | returnConstructor allowed includes setterHeader valueShape reference =>
      -- At a self-tail exit only the counts and closure blocks have to survive allocation.
      have empty := tailExtra allowed
      subst extra
      exact LocatedEntryRelation.closureConstructorLetRecursive (certified := certified)
        (nextFact := fun _ => True) (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration) includes checkedProgramInput directContext_eq
        callee.functionNames setterHeader valueShape reference (by decide)
        (fun _ _ => True.intro) (returns _ returnsReady.letDecl_next.returned)
  | returnScalar allowed boxHeader literalRefinement valueShape fit objectType =>
      have empty := tailExtra allowed
      subst extra
      obtain ⟨boxHeader⟩ := boxHeader
      exact LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
        (nextFact := fun _ => True) (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
        literalRefinement valueShape fit objectType
        (extra := fun allocation sourceState targetMemory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory)
        (fun _ _ => True.intro)
        (fun located edge (blocks : EmbeddedClosureHeapRelation _ code _ _) => by
          show EmbeddedClosureHeapRelation _ code _ _
          rw [CertiLean.Runtime.State.write_heap]
          exact blocks.transportAssign
            (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.assignment.assignResult
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.finalRelation)
        (returns _ returnsReady.letDecl_next.returned)
  | ret fvarId => exact returns fvarId returnsReady.returned
  | @literal _ _ owned borrowed room tagged shared declaration next literal literalRefinement
      valueShape scalarLiteral fresh outside kindedOutside sharedFresh spinesOutside _
      nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds closureBlocks
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      refine LocatedEntryRelation.scalarLiteralLetSimulation (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral located sourceTyped execution
        fun edge _ childTyped nextExecution => ?_
      have step := edge.execution.sourceEvaluation
      rw [valueShape] at step
      exact withEntryPremises_iff.mp
        (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra reservedValid rootAvoids
          rootBelow localsUnreserved edge.child
          (counts.assignLocation (by rw [CertiLean.Runtime.State.write_heap])
            edge.execution.targetExecution.finalRelation.runtime
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment)
          (ClosureCasesReadyOn.write_fact fresh outside kindedOutside sharedFresh spinesOutside
            (CertiLean.Runtime.scalarLiteralLet_unnamed
              (primitives := { primitives with call := R }) literalRefinement scalarLiteral
              step).2
            holds)
          (by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact closureBlocks.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              (BlockAllocation.Extends.refl allocation)
              (Memory.State.PreservesExistingBlocks.refl targetMemory)
              edge.execution.targetExecution.assignment
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation))
        (fun premise member =>
          letAssigns premise member located.entry.invariant.state.runtime
            edge.execution.targetExecution.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _) (BlockAllocation.Extends.refl allocation)
            (Memory.State.PreservesExistingBlocks.refl targetMemory)
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment (held premise member))
        childTyped rootExtension
        (rootFrame.assignLocation
          (localsUnreserved edge.execution.targetExecution.destinationLookup)
          edge.execution.targetExecution.assignment)
        nextExecution
  | objectCasesSpine member live layer discriminantObject armsJoins _ armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have objectTagAbsent :=
        callee.functionNames.objectTagLocalAbsent allocated
            (InlineHeaderClight.objectTagIdentifiers ids)
          identifier
      obtain ⟨_, discriminantLookup, objectType⟩ := (Option.any_eq_true ..).mp discriminantObject
      refine ClosureCountedRecursiveWith.objectTag slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType
        (.of_shape slice fun _ _ holds read => holds.2.2.2.2.2.objectTag member live read)
        preserves armsJoins (fun alternative member armContinuation armCall => ?_)
      have arm :=
        armsRecursive alternative member (returnsReady.alternative member) sharedClosures leaf tailExtra
          (executionContinuation := armContinuation)
      rw [armCall] at arm
      exact arm
  | @contractLet _ _ owned borrowed room tagged shared declaration next call moduleFree
      fresh outside kindedOutside sharedFresh spinesOutside _ nextRecursive =>
      obtain ⟨primitive, contractRefined⟩ := contractCalls
      refine ClosureCountedRecursiveWith.iff_bundled.mpr
        (LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
          (headroom := 0) (nextHeadroom := 0)
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LiveSpines spines owned borrowed source)
          (nextFact := fun source =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                CountsFit room source) ∧
              (∀ x ∈ tagged, ∀ value, source.read x = some value →
                ObjectTagDiscriminant source value) ∧
              CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
              (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
              LiveSpines spines owned borrowed source)
          (extra := ClosureHeapAnd code extra)
          (nextExtra := fun allocation sourceState targetMemory =>
            AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation sourceState
                targetMemory ∧
              ClosureHeapAnd code extra allocation sourceState targetMemory)
          (above := fun blocks _ _ => ∀ block, LocalBlock targetLocals block → blocks block)
          (ClosureHeapAnd.keepsPreserveTarget code preserves) ?_ (fun _ _ _ inFrame => .inl inFrame)
          call.target call.notTail
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.target.argumentTypes
            (by
              intro argument member erased
              rw [call.arguments_eq] at member
              obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
              cases erased))
          call.callLowering ?_ ?_
          (LocatedRecursiveWith.of_entryPremises_imp ?_
            (ClosureCountedRecursiveWith.iff_bundled.mp
              (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra))))
      · intro _ _ _ _ _ _ _ outcome kept
        refine ⟨outcome.finalRelation.runtime, ?_, fun premise member =>
          letAssigns premise member kept.1 outcome.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _) (BlockAllocation.Extends.refl _)
            (Memory.State.PreservesExistingBlocks.refl _) outcome.destinationLookup
            outcome.assignment (kept.2.2 premise member)⟩
        show EmbeddedClosureHeapRelation _ code _ _
        rw [CertiLean.Runtime.State.write_heap]
        exact kept.2.1.transportAssign (fun _ _ lookup => kept.1.heapAddressBelow lookup)
          (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
          outcome.assignment outcome.destinationLookup outcome.finalRelation
      · intro sourceState evaluatedState values result _ sourceTyped evaluation called
        have primitiveCall :=
          primitive _ _ _ _ _ called moduleFree _ call.target.functionLookup
        obtain ⟨reads, run⟩ :=
          contractRefined call.target.name values sourceState evaluatedState result
            (CallParameterTypes.typedCall (calls := primitives.call) call.parameterTypes
              sourceTyped evaluation primitiveCall)
            call.target.function call.target.functionLookup
        refine ⟨reads, ?_⟩
        intro blocks allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary aboveHolds related counts extraHolds valid argumentsRelated casted
        obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, ⟨finalCounts, finalExtra⟩, valueRelated, typed⟩ :=
          run blocks allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary related ⟨counts, extraHolds⟩ valid argumentsRelated casted
        exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
          finalRelated, finalCounts,
          ⟨{ finalRelated with
              avoidsReserved := fun address below inFrame =>
                finalRelated.avoidsReserved address below (aboveHolds _ inFrame) },
            finalExtra⟩,
          valueRelated, call.resultTyped _ _ _ _ primitiveCall typed⟩
      · intro sourceState evaluatedState value holds _ evaluation
        rw [call.target.value_eq] at evaluation
        obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
        obtain ⟨rfl, unheaped⟩ := call.pure _ _ _ _ (primitive _ _ _ _ _ called moduleFree _
          call.target.functionLookup)
        exact ClosureCasesReadyOn.write_fact fresh outside kindedOutside sharedFresh spinesOutside
          unheaped holds
      · intro _ _ _ held premise member
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inl rfl))
        rcases List.mem_cons.mp member with rfl | member
        · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
        rcases List.mem_singleton.mp member with rfl
        exact (held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
          (List.mem_singleton.mpr rfl)))))).2
  | @natural _ _ owned borrowed room tagged shared declaration next literal literalHeader
      literalRefinement valueShape range objectType fresh outside kindedOutside sharedFresh
      spinesOutside _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds closureBlocks
      refine withEntryPremises_iff.mpr fun held sourceTyped rootExtension rootFrame execution => ?_
      refine LocatedEntryRelation.naturalLetSimulation (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
        literalRefinement valueShape range objectType located sourceTyped execution
        fun edge _ childTyped nextExecution => ?_
      exact withEntryPremises_iff.mp
        (nextRecursive returnsReady.letDecl_next sharedClosures leaf tailExtra reservedValid rootAvoids
          rootBelow localsUnreserved edge.child
          ((counts.preserveTarget located.entry.invariant.state.runtime
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation).assign
            (by rw [CertiLean.Runtime.State.write_heap])
            edge.execution.targetExecution.finalRelation.runtime
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult)
          (ClosureCasesReadyOn.writeOwned_fact fresh outside kindedOutside sharedFresh
            spinesOutside (fun _ => nofun) holds)
          (by
            show EmbeddedClosureHeapRelation _ code _ _
            rw [CertiLean.Runtime.State.write_heap]
            exact closureBlocks.transportAssign
              (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.assignment.assignResult
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.finalRelation))
        (fun premise member =>
          letAssigns premise member located.entry.invariant.state.runtime
            edge.execution.targetExecution.finalRelation.runtime
            (CertiLean.Runtime.State.write_heap _ _ _)
            edge.execution.targetExecution.allocationExtension
            edge.execution.targetExecution.callPreservation
            edge.execution.targetExecution.destinationLookup
            edge.execution.targetExecution.assignment.assignResult (held premise member))
        childTyped (rootExtension.trans edge.execution.targetExecution.allocationExtension)
        ((rootFrame.trans
            (edge.execution.targetExecution.callPreservation.preservesReservedBlocks
              fun block member => rootFrame.validBlock (reservedValid block member))).assignLocation
          (localsUnreserved edge.execution.targetExecution.destinationLookup)
          edge.execution.targetExecution.assignment.assignResult)
        nextExecution
  | @natArith _ _ owned borrowed room tagged shared declaration next untailed call undeclared
      lowering notTail variables grows runs freshOwned freshBorrowed freshTagged roomFits
      nextReady =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact ClosureBigCasesReadyOn.natLetRecursiveWith checkedProgramInput resultsObjects
        baseContext_eq call lowering notTail variables grows runs
        (fun called => Source.closedCall_prim
          (contractCalls.1 _ _ _ _ _ called undeclared _ call.functionLookup))
        freshOwned freshBorrowed freshTagged roomFits nextReady returnsReady allocated
        applicationsWith preserves decrements releases increments letAssigns erases frees
        contractCalls.2 (leaf untailed) reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨⟨holds.1.1.closures_true, holds.1.2⟩, holds.2.1⟩ closureBlocks
  | forget keptTagged _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
        closureBlocks
      exact nextRecursive returnsReady sharedClosures leaf tailExtra reservedValid rootAvoids rootBelow
        localsUnreserved located counts
        ⟨holds.1, fun x member => holds.2.1 x (keptTagged x member), holds.2.2.1,
          fun allowed x member => holds.2.2.2.1 allowed x (keptTagged x member), holds.2.2.2.2⟩
        closureBlocks

omit closed refined entries applications in
/-- The original simulation permits arbitrary extra premises because its terminal
rules only return values already present in the frame. -/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveAt
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared kinded : List FVarId}
    {applies closures tails : Bool} {contracts : Name → Option Clight.Function}
    {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared body after)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {relation :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model { primitives with call := R }) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (leaf :
      tails = false →
        ∀ {owned borrowed : List FVarId} {room : Nat} {body : Code .impure}
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
              callee paps owned borrowed room body after contracts →
            ReturnTypeReadiness.CodeReady callee.directContext returnType body →
            ClosureCountedRecursiveWith program runtime { primitives with call := R }
              projectionIds callee.directContext callee.lowered functionContinuation
              executionContinuation targetLocals rootAllocation reserved rootMemory sourceJoins
              (.returned result bodyState)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation))
              code 0
              (fun source =>
                CertiLean.Runtime.OwnedLocalsReady owned borrowed source true ∧
                  CountsFit room source)
              extra body)
    (returns :
      ∀ (fvarId : FVarId) {fact : Runtime.State → Prop}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        ReturnTypeReadiness.ReturnReady callee.directContext returnType fvarId →
          ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
            callee.directContext callee.lowered functionContinuation executionContinuation
            targetLocals rootAllocation reserved rootMemory sourceJoins
            (.returned result bodyState)
            (FramedResultRelation reserved rootMemory returnType
              (relation executionContinuation.callContinuation))
            code 0 fact extra (.return fvarId))
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit room source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (relation executionContinuation.callContinuation)))
    (contractCalls :
      (∀ name arguments state finalState result, R name arguments state finalState result →
          (∀ d ∈ P, d.name ≠ name) → ∀ function, contracts name = some function →
            primitives.call name arguments state finalState result) ∧
        CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds
          P contracts primitives.call := by
      exact ⟨(fun _ _ _ _ _ _ _ _ mapped => nomatch mapped),
        fun _ _ _ _ _ _ _ mapped => nomatch mapped⟩) :
    ClosureCountedRecursiveWith program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (relation executionContinuation.callContinuation))
      code 0
      (fun source =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
            CountsFit room source) ∧
          (∀ x ∈ tagged, ∀ value, source.read x = some value →
            ObjectTagDiscriminant source value) ∧
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
          (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
          LiveSpines spines owned borrowed source)
      extra body :=
  ClosureCasesReadyOn.closureCountedRecursiveExits checkedProgramInput resultsObjects
    baseContext_eq codePointers ready returnsReady sharedClosures allocated applicationsWith
    preserves decrements releases erases frees increments letAssigns others leaf returns restarts
    contractCalls (fun h => nomatch h)

/--
**The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises**, at the counted result relation at headroom 0:
`ClosureCasesReadyOn.closureCountedRecursiveAt` at `CountedResultRelation`, whose `leaf` is
`ClosureOwnedBodyReady.closureCountedRecursiveWith` (from the calls `closed`, `refined`, `entries`,
the applications `applications` and `applicationsWith`, the kept premises and the Nat calls of the
body at `contracts`, `contractsRefine`) and whose `returns` is
`LocatedEntryRelation.countedReturnRecursive` under the further entry premises
(`LocatedRecursiveWith.append_entryPremises`). The body may also have contract call
`let`s of the map `contracts` of the contract primitives to their C functions: the calls of `R`
outside `P` are calls of the primitives, since they are closed calls of `P` (`closed`,
`Source.closedCall_prim_of_undeclared`), and the typed calls of the primitives refine over
`contracts` from the worlds of `CountsReady 0`, the closure blocks and `extra` (`contractsRefine`,
which holds by default at the empty map `contracts := fun _ => none`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyOn.closureCountedRecursiveOn
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared kinded : List FVarId}
    {applies closures tails : Bool} {contracts : Name → Option Clight.Function}
    {spines : List (FVarId × List Nat)}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed room tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (others :
      kinded ≠ [] → ∃ premise ∈ extra, ∀ allocation state memory, premise allocation state memory →
        OtherHeaders allocation.embedding state.heap memory)
    (restarts :
      tails = true →
        ∀ {owned borrowed : List FVarId} {room : Nat} {tagged shared : List FVarId}
          {closures : Bool} {declaration : LetDecl .impure} {next : Code .impure}
          (site : SelfTailSite callee.directContext declaration next)
          {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          spinesPassed spines spines (owned ++ borrowed) callee.declaration.params.toList
              site.argumentArray.toList = true →
            movedArguments owned site.argumentArray.toList = true →
            SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
              { primitives with call := R } projectionIds targetLocals rootAllocation
              (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
              declaration.fvarId
              (CountsReady 0 :: (fun _ source _ =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
                  CountsFit room source) ∧
                (∀ x ∈ tagged, ∀ value, source.read x = some value →
                  ObjectTagDiscriminant source value) ∧
                CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
                (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
                LiveSpines spines owned borrowed source) ::
                (fun allocation sourceState targetMemory =>
                  EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                    targetMemory) :: extra)
              (FramedResultRelation reserved rootMemory returnType
                (CountedResultRelation program runtime { primitives with call := R } projectionIds
                  executionContinuation.callContinuation targetLocals rootAllocation 0)))
    (contractsRefine :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        contracts primitives.call := by
      exact fun _ _ _ _ _ _ _ mapped => nomatch mapped) :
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
          LiveSpines spines owned borrowed source)
      extra body :=
  ClosureCasesReadyOn.closureCountedRecursiveAt checkedProgramInput resultsObjects
    baseContext_eq codePointers ready returnsReady sharedClosures
    allocated applicationsWith preserves decrements releases erases frees increments letAssigns
    others
    (relation := fun continuation =>
      CountedResultRelation program runtime { primitives with call := R } projectionIds
        continuation targetLocals rootAllocation 0)
    (fun _ => fun ready returnsReady =>
      ready.closureCountedRecursiveWith checkedProgramInput closed refined entries applications
        resultsObjects baseContext_eq codePointers applicationsWith preserves decrements releases
        erases frees increments letAssigns contractsRefine returnsReady)
    (fun fvarId _ _ ready =>
      (LocatedEntryRelation.countedReturnRecursive fvarId ready
        (Nat.le_refl 0)).append_entryPremises _)
    restarts
    ⟨fun _ _ _ _ _ call undeclared _ _ =>
      Source.closedCall_prim_of_undeclared (closed _ _ _ _ _ call) undeclared,
      contractsRefine⟩

/-- **The simulation of object `cases` and closure applications in front of closure applications, at
further entry premises**, for the certificates with no `cases` on a discriminant of any kind:
`ClosureCasesReadyOn.closureCountedRecursiveOn` at `kinded := []`, where `KindedBounded` holds at
every state (`KindedBounded.nil`). -/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursiveWith
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared : List FVarId}
    {applies closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies owned borrowed room tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise) :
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
          (applies = true → TaggedApart owned tagged source))
      extra body := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
  exact ClosureCasesReadyOn.closureCountedRecursiveOn checkedProgramInput closed refined entries
    applications resultsObjects baseContext_eq codePointers ready returnsReady sharedClosures
    allocated applicationsWith preserves decrements releases erases frees increments letAssigns
    (fun nonempty => absurd rfl nonempty) (fun allowed => absurd allowed Bool.false_ne_true)
    (contractsRefine := fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds.1, holds.2.1, holds.2.2.1, holds.2.2.2, KindedBounded.nil,
      fun _ _ member => nomatch member⟩

/--
**The simulation of object `cases` and closure applications in front of closure applications.** It
is `ClosureCasesReadyWith.closureCountedRecursiveWith` at `extra := []`, with `applications` as
both application contracts: under the premises of `ClosureOwnedBodyReady.closureCountedRecursive`,
at the entry locals `targetLocals` of `callee.lowered.function` (`allocated`, so no local shadows
`lean_obj_tag`), every body certified by
`ClosureCasesReadyWith … paps applies owned borrowed room tagged shared` whose returns have the
representation of `returnType` has a `ClosureCountedRecursive` simulation over the primitives with
calls `R`, at `code`, headroom 0 and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at
`closures`, the counts have room for `room`, each local of `tagged` holds a constructor value, the
values of `shared` are `SharedValues` and, when `applies` is `true`, the owned locals do not reach
the objects of `tagged` (`TaggedApart`), at every `closures` that is `false` when `shared` is not
empty (`sharedClosures`).
-/
theorem
    _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClosureCasesReadyWith.closureCountedRecursive
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared : List FVarId}
    {applies closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
        paps applies owned borrowed room tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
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
          (applies = true → TaggedApart owned tagged source))
      body :=
  ready.closureCountedRecursiveWith checkedProgramInput closed refined entries applications
    resultsObjects baseContext_eq codePointers returnsReady sharedClosures allocated (extra := [])
    (applicationsWith := applications) (preserves := fun _ member => nomatch member)
    (decrements := fun _ member => nomatch member) (releases := fun _ member => nomatch member)
    (erases := fun _ member => nomatch member) (frees := fun _ member => nomatch member)
    (increments := fun _ member => nomatch member) (letAssigns := fun _ member => nomatch member)

/--
**The simulation of object `cases` in front of closure applications.** It is
`ClosureCasesReadyWith.closureCountedRecursive` at `applies := false`, whose last conjunct of the
fact every state meets: under the premises of `ClosureOwnedBodyReady.closureCountedRecursive`, at
the entry locals `targetLocals` of `callee.lowered.function` (`allocated`), every body certified by
`ClosureCasesReady … paps owned borrowed room tagged shared` whose returns have the representation
of `returnType` has a `ClosureCountedRecursive` simulation over the primitives with calls `R`, at
`code`, headroom 0 and the fact that `owned` and `borrowed` are `OwnedLocalsReady` at `closures`,
the counts have room for `room`, each local of `tagged` holds a constructor value and the values
of `shared` are `SharedValues`, at every `closures` that is `false` when `shared` is not empty
(`sharedClosures`).
-/
theorem closureCountedRecursive
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {owned borrowed : List FVarId}
    {room : Nat}
    {tagged shared : List FVarId}
    {closures : Bool}
    {body : Code .impure}
    (ready :
      ClosureCasesReady certified program runtime projectionIds P primitives functions callee
        paps owned borrowed room tagged shared body)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType body)
    (sharedClosures : closures = true → shared = [])
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State} :
    ClosureCountedRecursive program runtime { primitives with call := R } projectionIds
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
          CertiLean.Runtime.SharedValues (shared.filterMap source.read) source)
      body :=
  LocatedEntryRelation.ClosureCountedRecursive.strengthen
    (ClosureCasesReadyWith.closureCountedRecursive checkedProgramInput closed refined entries
      applications resultsObjects baseContext_eq codePointers ready returnsReady sharedClosures
      allocated)
    fun _ holds => ⟨holds.1, holds.2.1, holds.2.2, nofun⟩

end

end ClosureCasesReady

end CertiLean.CompCert.V318.Concrete.Runtime
