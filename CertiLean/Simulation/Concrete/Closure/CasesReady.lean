/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.BorrowPrefix

/-!
# The readiness of bodies with object `cases` and closure applications

`ClosureCasesReadyOn` and its instances `ClosureCasesReadyWith` and `ClosureCasesReady` give one constructor for
each node of a body that releases owned parameters, splits on object parameters and applies closures.
`Closure/ObjTag.lean` proves that a ready body runs.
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

/--
`ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
applies kinded tails spines contracts owned borrowed tagged shared code`: when `tails` is
`false` (`untailed`), `code` is certified by `ClosureOwnedBodyReady … paps owned borrowed`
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
`ClosureCasesReadyOn … (y :: rest) [] tagged []` (`applyErased`), or the same closure application,
where erased arguments may occur beside `y₁ … yₙ` (`erasedBox`, as in
`ClosureOwnedBodyReady.apply`), for primitives whose closure applications return constructor values
(`ApplicationsReturnConstructors`), at a runtime with the object-tag layer, in front of a `cases` on
its result `y` of object type whose arms emit no join point and are certified by
`ClosureCasesReadyOn … (y :: rest) [] tagged []` (`applyCases`), or `code` is a nonpersistent
increment `inc x n c false` by `n ≤ LEAN_RC_INC_MAX`
of a local `x` among `owned` or `borrowed` (`source`), at a runtime with the reference-count layer,
in front of a code certified by `ClosureCasesReadyOn … (List.replicate n x ++ owned) borrowed
tagged shared` (`increment`), as in `ClosureOwnedBodyReady.increment`, or,
when `shared` is empty (`unshared`), `code` is a decrement `dec x 1 c false none` of an owned local
`x` (`member`), at a runtime with the reference-count layer, with every local of `tagged` owned
other than `x` (`taggedOwned`), in front of a code certified by
`ClosureCasesReadyOn … (owned.erase x) [] tagged []` (`decrementOwned`), or `code` is a
field projection `let y := x.i` of an owned or borrowed local `x` (`source`) with an object type,
whose name `y` is none of `owned`, `tagged` and `shared` (`fresh`, `outside`, `sharedFresh`), at the
projection identifiers of the generated-main inline header, in front of a code certified by
`ClosureCasesReadyOn … owned (y :: borrowed) tagged shared` (`projection`), as in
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
    List FVarId → List FVarId → List FVarId → List FVarId → Code .impure →
      optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
        (fun _ _ _ _ => True) → optParam Bool false → Prop where
  /-- Borrow through a path while retaining the owning roots. -/
  | retain
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      {body : Code .impure} {finalOwned finalBorrowed : List FVarId}
      {final : Code .impure}
      (path :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final owned borrowed [] body)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
          paps applies kinded tails spines contracts finalOwned finalBorrowed tagged shared
          final after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared body after exits
  | owned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      {code : Code .impure}
      (ready :
        ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
          callee paps owned borrowed code after contracts)
      (untailed : tails = false) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared code after exits
  | objectCases
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts owned borrowed tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | decrementShared
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (includes : RefCountRuntimeLayer.Includes runtime)
      (member : objectId ∈ shared)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed tagged
          (shared.erase objectId) next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.dec objectId 1 check false none next) after exits
  | applyErased
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) []
          tagged []
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next)
        after exits
  | applyCases
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) []
            tagged []
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩)))
        after exits
  | increment
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts (List.replicate count objectId ++ owned)
          borrowed tagged shared next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.inc objectId count check false next) after exits
  | decrementOwned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies kinded tails spines contracts (owned.erase objectId) [] tagged []
          next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.dec objectId 1 check false none next) after exits
  | projection
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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

          tagged shared
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next)
        after exits
  | decrementOwnedKnown
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies kinded tails spines contracts (owned.erase objectId) [] tagged []
          next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.dec objectId 1 check false (some objects) next) after exits
  | objectCasesKinded
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts owned borrowed tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | unbox
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies kinded tails spines contracts owned borrowed tagged shared next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next)
        after exits
  | scalarIf
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts owned borrowed tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | scalarSwitch
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts owned borrowed tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  | selfTail
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next)
        after exits
  /-- Return a heap constructor directly at a loop exit. Its fields move into the result,
  so no ownership fact for the body beyond the return is needed. -/
  | returnConstructor
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      {declaration : LetDecl .impure}
      (allowed : exits = true)
      {info : CtorInfo} {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration (.return declaration.fvarId)) after exits
  /-- Transfer the owned arguments into a fresh constructor. The next step may wrap it
  in another constructor or pass it to the next iteration. -/
  | constructorOwned
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId}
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
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
          paps applies kinded tails spines contracts (declaration.fvarId :: rest) borrowed
          [] [] next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed [] []
        (.let declaration next) after exits
  /-- A nullary constructor exits through the scalar box header. -/
  | returnScalar
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration (.return declaration.fvarId)) after exits
  | ret
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
      (fvarId : FVarId) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.return fvarId) after exits
  | literal
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies kinded tails spines contracts owned borrowed tagged shared next
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next)
        after exits
  | objectCasesSpine
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            callee paps applies kinded tails spines contracts owned borrowed tagged shared
            alternative.getCode after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) after exits
  /-- `let y := f xs; next` of a contract primitive `f` that `contracts` takes to its C function,
  whose results hold no heap reference (`ContractLet`) and that no declaration of `P` defines
  (`moduleFree`), whose name `y` is none of `owned`, `tagged`, `kinded`, `shared` and the
  locals of `spines` (`fresh`, `outside`, `kindedOutside`, `sharedFresh`, `spinesOutside`), in
  front of a code certified at the same lists. -/
  | contractLet
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies kinded tails spines contracts owned borrowed tagged shared
          next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next) after exits
  /-- `let y := n; next` of a natural literal `n < UInt32.size` with an object-represented
  destination, the boxed scalar `lean_box(n)` that names no heap object, whose name `y` is none
  of `owned`, `tagged`, `kinded`, `shared` and the locals of `spines` (`fresh`, `outside`,
  `kindedOutside`, `sharedFresh`, `spinesOutside`), in front of a code certified with `y` owned
  too. -/
  | natural
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          borrowed tagged shared next after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next) after exits

  /-- `let m := f args; next` of a call of a function of `contracts` outside `P` (`call`,
  `undeclared`), whose source call keeps the state or allocates one big number (`grows`) and runs
  at `contracts` (`runs`), whose name `m` is none of `owned`, `borrowed` and `tagged`, in front of a
  code certified by `ClosureBigCasesReadyOn` at `m`, which holds `m` apart from the owned locals
  across decrements, increments, projections and object `cases` up to the closure applications
  that consume it; the bodies after them are owned bodies, so `tails` is `false`. -/
  | natArith
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
            CountsFit 0 sourceState →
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
      (nextReady :
        ClosureBigCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps contracts declaration.fvarId owned borrowed tagged next after) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared
        (.let declaration next) after exits
  /-- A code certified at the tagged locals `kept`, each of them a local of `tagged`
  (`keptTagged`), is certified at `tagged`: the facts of the tagged locals hold of fewer of them,
  so a release of a tagged local can follow. -/
  | forget
      {exits : Bool} {after : (Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop}
      {owned borrowed : List FVarId} {tagged shared kept : List FVarId}
      {code : Code .impure}
      (keptTagged : ∀ x ∈ kept, x ∈ tagged)
      (nextReady :
        ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
          callee paps applies kinded tails spines contracts owned borrowed kept shared code
          after exits) :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies kinded tails spines contracts owned borrowed tagged shared code after exits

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
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
    (nextReady :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions
        callee paps applies kinded tails spines contracts (declaration.fvarId :: rest) []
        tagged []
        next after exits) :
    ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
      paps applies kinded tails spines contracts owned borrowed tagged shared
      (.let declaration next)
      after exits :=
  ClosureCasesReadyOn.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
    (by simp [arguments_eq])
    (by rw [arguments_eq, List.filter_map]
        exact congrArg _ (List.filter_eq_self.mpr fun _ _ => rfl))
    perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes
    nextReady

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
    (owned borrowed : List FVarId) (tagged shared : List FVarId)
    (code : Code .impure)
    (after : optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
      (fun _ _ _ _ => True)) : Prop :=
  ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee paps
    applies [] false [] (fun _ => none) owned borrowed tagged shared code after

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
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
    {code : Code .impure}
    (ready :
      ClosureOwnedBodyReady certified program runtime projectionIds P primitives functions
        callee paps owned borrowed code) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared code :=
  ClosureCasesReadyOn.owned ready rfl

/-- An object `cases` on a tagged local is certified when its arms are. -/
theorem ClosureCasesReadyWith.objectCases
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies owned borrowed tagged shared alternative.getCode) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  ClosureCasesReadyOn.objectCases member layer discriminantObject armsJoins armsReady

/-- A decrement of a shared local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.decrementShared
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
    {objectId : FVarId} {check : Bool} {next : Code .impure}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (member : objectId ∈ shared)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies owned borrowed tagged (shared.erase objectId) next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared (.dec objectId 1 check false none next) :=
  ClosureCasesReadyOn.decrementShared decrementRefinement header includes member nextReady

/-- A closure application in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.apply
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (declaration.fvarId :: rest) [] tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared (.let declaration next) :=
  ClosureCasesReadyOn.apply allowed header value_eq size_eq objectType bounded argumentTypes
    arguments_eq perm fresh outside (fun _ member => nomatch member)
    (fun _ member => nomatch member) unshared keeps keepsUnreached
    (fun nonempty => absurd rfl nonempty) nextReady

/-- A closure application in front of a `cases` on its result is certified when its arms are. -/
theorem ClosureCasesReadyWith.applyCases
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
          callee paps applies (declaration.fvarId :: rest) [] tagged [] alternative.getCode) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared
      (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩))) :=
  ClosureCasesReadyOn.applyCases allowed header value_eq size_eq objectType bounded argumentTypes
    erasedBox arguments_eq perm fresh outside (fun _ member => nomatch member)
    (fun _ member => nomatch member) unshared keeps keepsUnreached
    (fun nonempty => absurd rfl nonempty) returnsConstructors layer resultObject armsJoins
    armsReady

/-- An increment of an owned or borrowed local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.increment
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (small : count ≤ 0x10000)
    (source : objectId ∈ owned ∨ objectId ∈ borrowed)
    (nextReady :
      ClosureCasesReadyWith certified program runtime projectionIds P primitives functions
        callee paps applies (List.replicate count objectId ++ owned) borrowed tagged shared
        next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared
      (.inc objectId count check false next) :=
  ClosureCasesReadyOn.increment includes header small source nextReady

/-- A decrement of an owned local in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.decrementOwned
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
        callee paps applies (owned.erase objectId) [] tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared (.dec objectId 1 check false none next) :=
  ClosureCasesReadyOn.decrementOwned decrementRefinement header includes member taggedOwned unshared
    nextReady

/-- A field projection in front of a certified body is certified. -/
theorem ClosureCasesReadyWith.projection
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
        callee paps applies owned (declaration.fvarId :: borrowed) tagged shared next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared (.let declaration next) :=
  ClosureCasesReadyOn.projection projectionIds_eq certificate composites_eq valueShape objectType
    source fresh outside (fun _ member => nomatch member) sharedFresh rfl nextReady

/-- A decrement of an owned local with a known number of object fields in front of a certified
body is certified. -/
theorem ClosureCasesReadyWith.decrementOwnedKnown
    {owned borrowed : List FVarId} {tagged shared : List FVarId}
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
        callee paps applies (owned.erase objectId) [] tagged [] next) :
    ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee
      paps applies owned borrowed tagged shared
      (.dec objectId 1 check false (some objects) next) :=
  ClosureCasesReadyOn.decrementOwnedKnown decrementRefinement header includes fit member taggedOwned
    unshared nextReady

end

/-- `ClosureCasesReady … paps owned borrowed tagged shared code` is
`ClosureCasesReadyWith … paps false owned borrowed tagged shared code`: the certificates with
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
    (owned borrowed : List FVarId) (tagged shared : List FVarId)
    (code : Code .impure)
    (after : optParam ((Name → Value) → BlockAllocation → Runtime.State → Memory.State → Prop)
      (fun _ _ _ _ => True)) : Prop :=
  ClosureCasesReadyWith certified program runtime projectionIds P primitives functions callee paps
    false owned borrowed tagged shared code after

/-- A write to an untracked name preserves the live path invariant. -/
theorem ClosureCasesReadyOn.write_paths {wide : Bool} {owned borrowed tagged shared kinded : List FVarId}
    {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} {fvarId : FVarId} {written : CertiLean.Runtime.Value}
    (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ fvarId.name)
    (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ fvarId.name)
    (scalar : ∀ address, written ≠ .heap address)
    (holds :
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
          CountsFit 0 source) ∧
        (∀ x ∈ tagged, ∀ value, source.read x = some value →
          ObjectTagDiscriminant source value) ∧
        CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
        (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
        LivePaths wide spines owned borrowed source) :
    (CertiLean.Runtime.OwnedLocalsReady owned borrowed (source.write fvarId written)
          closures ∧
        CountsFit 0 (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart owned tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LivePaths wide spines owned borrowed (source.write fvarId written) := by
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
the write of a local `fvarId` as in `ClosureCasesReadyOn.write_paths`: a value that names no heap
object joins the owned locals (`OwnedLocalsReady.cons_unnamed`, `TaggedApart.writeOwned`), and
`fvarId` is none of the locals of `spines`. -/
theorem ClosureCasesReadyOn.writeOwned_paths {wide : Bool} {owned borrowed tagged shared kinded : List FVarId}
    {applies closures : Bool} {spines : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} {fvarId : FVarId} {written : CertiLean.Runtime.Value}
    (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ fvarId.name)
    (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ fvarId.name)
    (scalar : ∀ address, written ≠ .heap address)
    (holds :
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
          CountsFit 0 source) ∧
        (∀ x ∈ tagged, ∀ value, source.read x = some value →
          ObjectTagDiscriminant source value) ∧
        CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
        (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
        LivePaths wide spines owned borrowed source) :
    (CertiLean.Runtime.OwnedLocalsReady (fvarId :: owned) borrowed
          (source.write fvarId written) closures ∧
        CountsFit 0 (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart (fvarId :: owned) tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LivePaths wide spines (fvarId :: owned) borrowed (source.write fvarId written) := by
  have kept := ClosureCasesReadyOn.write_paths fresh outside kindedOutside sharedFresh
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

section

variable {owned borrowed tagged shared kinded : List FVarId} {applies closures : Bool}
    {spines : List (FVarId × List Nat)} {source : CertiLean.Runtime.State} {fvarId : FVarId}
    {written : CertiLean.Runtime.Value} (fresh : ∀ other ∈ owned, other.name ≠ fvarId.name)
    (outside : ∀ other ∈ tagged, other.name ≠ fvarId.name)
    (kindedOutside : ∀ other ∈ kinded, other.name ≠ fvarId.name)
    (sharedFresh : ∀ other ∈ shared, other.name ≠ fvarId.name)
    (spinesOutside : ∀ entry ∈ spines, entry.1.name ≠ fvarId.name)
    (scalar : ∀ address, written ≠ .heap address)
    (holds :
      (CertiLean.Runtime.OwnedLocalsReady owned borrowed source closures ∧
          CountsFit 0 source) ∧
        (∀ x ∈ tagged, ∀ value, source.read x = some value →
          ObjectTagDiscriminant source value) ∧
        CertiLean.Runtime.SharedValues (shared.filterMap source.read) source ∧
        (applies = true → TaggedApart owned tagged source) ∧ KindedBounded kinded source ∧
        LiveSpines spines owned borrowed source)

include owned borrowed tagged shared kinded applies closures spines source fvarId written fresh
    outside kindedOutside sharedFresh spinesOutside scalar holds

/-- The source fact of `ClosureCasesReadyOn.closureCountedRecursiveAt` survives the write of a local
`fvarId` that is none of `owned`, `tagged`, `kinded`, `shared` and the locals of `spines` (`fresh`,
`outside`, `kindedOutside`, `sharedFresh`, `spinesOutside`) with a value that names no heap object
(`scalar`): the write keeps the heap and the reads of those locals (`OwnedLocalsReady.write`,
`CountsFit.write`, `ObjectTagDiscriminant.of_heap_eq`, `SharedValues.of_heap_eq`,
`TaggedApart.write`, `KindedBounded.write`, `LiveSpines.write`). -/
theorem ClosureCasesReadyOn.write_fact :
    (CertiLean.Runtime.OwnedLocalsReady owned borrowed (source.write fvarId written)
          closures ∧
        CountsFit 0 (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart owned tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LiveSpines spines owned borrowed (source.write fvarId written) :=
  ClosureCasesReadyOn.write_paths (wide := false) fresh outside kindedOutside sharedFresh
    spinesOutside scalar holds

/-- The source fact of `ClosureCasesReadyOn.closureCountedRecursiveAt` at `fvarId :: owned` after
the write of a local `fvarId` as in `ClosureCasesReadyOn.write_fact`: a value that names no heap
object joins the owned locals (`OwnedLocalsReady.cons_unnamed`, `TaggedApart.writeOwned`), and
`fvarId` is none of the locals of `spines`. -/
theorem ClosureCasesReadyOn.writeOwned_fact :
    (CertiLean.Runtime.OwnedLocalsReady (fvarId :: owned) borrowed
          (source.write fvarId written) closures ∧
        CountsFit 0 (source.write fvarId written)) ∧
      (∀ x ∈ tagged, ∀ value, (source.write fvarId written).read x = some value →
        ObjectTagDiscriminant (source.write fvarId written) value) ∧
      CertiLean.Runtime.SharedValues (shared.filterMap (source.write fvarId written).read)
        (source.write fvarId written) ∧
      (applies = true → TaggedApart (fvarId :: owned) tagged (source.write fvarId written)) ∧
      KindedBounded kinded (source.write fvarId written) ∧
      LiveSpines spines (fvarId :: owned) borrowed (source.write fvarId written) :=
  ClosureCasesReadyOn.writeOwned_paths (wide := false) fresh outside kindedOutside sharedFresh
    spinesOutside scalar holds

end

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

end CertiLean.CompCert.V318.Concrete.Runtime
