/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Owned.BigCheck
public import CertiLean.Simulation.Concrete.Body.Covered.Cases
public import CertiLean.Simulation.Concrete.Closure.BigCases
public import CertiLean.Simulation.Concrete.Closure.Borrow
public import CertiLean.Simulation.Concrete.Closure.ObjTagFacts
public import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
public import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
public import CertiLean.Simulation.Concrete.Closure.OwnedBody
public import CertiLean.Simulation.Concrete.Closure.Projection
public import CertiLean.Simulation.Concrete.Closure.RefCountWith
public import CertiLean.Simulation.Concrete.Closure.Shared
public import CertiLean.Simulation.Concrete.Closure.SpineLive

import all Lean.Compiler.LCNF.Basic

/-!
# Reads and counts before the released parameters

`BorrowPrefix` is the readiness of a body that reads fields and counts borrowed locals before its first
release, and `BorrowPrefix.apply` adds a closure application to it. `Closure/ObjTag.lean` runs it.
-/

@[expose] public section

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
    (final : Code .impure) :
    List FVarId → List FVarId → List (FVarId × FVarId) → Code .impure → Prop where
  | done {links : List (FVarId × FVarId)} :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final finalOwned finalBorrowed links final
  | applyErased
      {owned borrowed : List FVarId} {links : List (FVarId × FVarId)}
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
      (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ declaration.fvarId.name)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          (declaration.fvarId :: rest) (links.map Prod.fst) [] next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          owned borrowed links (.let declaration next)
  | increment
      {owned borrowed : List FVarId} {links : List (FVarId × FVarId)}
      {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (tail :
        BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          (List.replicate count objectId ++ owned) borrowed links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          owned borrowed links (.inc objectId count check false next)
  | decrementOwned
      {owned borrowed : List FVarId} {links : List (FVarId × FVarId)}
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
          tagged shared finalOwned finalBorrowed final
          (owned.erase objectId) (links.map Prod.fst) links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          owned borrowed links (.dec objectId 1 check false none next)
  | decrementOwnedKnown
      {owned borrowed : List FVarId} {links : List (FVarId × FVarId)}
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
          tagged shared finalOwned finalBorrowed final
          (owned.erase objectId) (links.map Prod.fst) links next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          owned borrowed links (.dec objectId 1 check false (some objects) next)
  | projection
      {owned borrowed : List FVarId} {links newLinks : List (FVarId × FVarId)}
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
          tagged shared finalOwned finalBorrowed final
          owned (declaration.fvarId :: borrowed) newLinks next) :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
          tagged shared finalOwned finalBorrowed final
          owned borrowed links (.let declaration next)

/-- The original borrowing rule for applications with only local arguments.
Its argument equation excludes erased slots and preserves every consumed local. -/
theorem BorrowPrefix.apply
    {runtimeHeader : Program.HeaderBoundary}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {applies : Bool}
    {kinded : List FVarId} {spines : List (FVarId × List Nat)}
    {tagged shared finalOwned finalBorrowed : List FVarId}
    {final : Code .impure}
    {owned borrowed : List FVarId} {links : List (FVarId × FVarId)}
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
    (valid : ∀ p ∈ links, p.1 ∈ borrowed ∧ p.2 ∈ rest ∧ p.1.name ≠ declaration.fvarId.name)
    (tail :
      BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
        tagged shared finalOwned finalBorrowed final
        (declaration.fvarId :: rest) (links.map Prod.fst) [] next) :
    BorrowPrefix runtimeHeader program runtime projectionIds primitives callee applies kinded spines
        tagged shared finalOwned finalBorrowed final
        owned borrowed links (.let declaration next) :=
  BorrowPrefix.applyErased allowed header value_eq size_eq objectType bounded argumentTypes
    (by simp [arguments_eq])
    (by rw [arguments_eq, List.filter_map]
        exact congrArg _ (List.filter_eq_self.mpr fun _ _ => rfl))
    perm fresh outside kindedOutside spinesFresh unshared keeps keepsUnreached keepsShapes
    valid tail

end CertiLean.CompCert.V318.Concrete.Runtime
