/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DecrementReady
public import CertiLean.Simulation.Concrete.Heap.OwnedFlow

import all Lean.Compiler.LCNF.Basic

/-!
# The owned-locals flow as the facts of the counted route

The counted contract route (`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnSites`) reads one
optional fact per code node (`CountedSites`). This module takes the facts of the owned-locals flow,
`fun code => some (OwnedFlow.Holds signature context frame code)`, and proves every site of
`CountedSites` but the `let`s:

* `OwnedFlow.Holds.dec_eq`: a nonpersistent `dec` with `Holds` drops one reference of an owned
  local (`OwnedFlow` has no other nonpersistent `dec`), at every check flag.
* `CountedSites.of_ownedFlow`: at these facts a nonpersistent `inc`, a persistent `inc` and every
  arm of a `cases` step to the fact of the code they enter (`OwnedFlow.Holds.increment`,
  `persistentIncrement`, `alternative`), and every nonpersistent `dec` is `CountedDropReady`, ending
  in the fact of the code after it (`CountedDropReady.of_decrementReady` at
  `OwnedFlow.Holds.decrementReady` and `OwnedFlow.Holds.decrement`), under the laws
  `KeepsDecrement` and `KeepsRelease` of the tie. The `let` sites are its one premise.

Both hold for every program, frame, state and object.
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
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- A nonpersistent `dec x n c false objects` with `OwnedFlow.Holds` drops one reference
(`n = 1`) of an object that is not a big number (`objects = none`), and `Holds` at the same `dec`
with every check flag. -/
theorem OwnedFlow.Holds.dec_eq {signature : Name → Option (List Bool × Nat)}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat}
    {next : Code .impure} {h}
    (holds :
      OwnedFlow.Holds signature context frame (.dec objectId count check false objects next h)
        state) :
    count = 1 ∧ objects = none ∧
      ∀ recheck,
        OwnedFlow.Holds signature context frame (.dec objectId 1 recheck false none next)
          state := by
  obtain ⟨headroom, owned, flow, fact⟩ := holds
  cases flow with
  | dec reorder nextFlow =>
    exact ⟨rfl, rfl, fun _ => ⟨headroom, owned, .dec reorder nextFlow, fact⟩⟩

/-- **The `let` step at a value that is neither a call nor a constructor.** Such a `let` with
`OwnedFlow.Holds` is a read `let` (`ReadLet`), so it keeps the state and writes a local that no
owned local names: `Holds` of the code after it, without the typing and call premises of
`OwnedFlow.Holds.letStep`. -/
theorem OwnedFlow.Holds.otherLetStep {signature : Name → Option (List Bool × Nat)}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {primitives : CertiLean.Runtime.Primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (notCall : ∀ callee arguments, declaration.value ≠ .fap callee arguments)
    (notCtor : ∀ info arguments, declaration.value ≠ .ctor info arguments) :
    CountedLetStep primitives
      (some (OwnedFlow.Holds signature context frame (.let declaration next)))
      (some (OwnedFlow.Holds signature context frame next)) declaration := by
  intro state later result holds evaluation
  obtain ⟨headroom, owned, flow, fact, ownedBoxed, fits, bounded⟩ := holds
  cases flow with
  | read reads fresh nextFlow =>
    obtain rfl := reads.evalLet evaluation
    exact ⟨headroom, owned, nextFlow, ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩,
      ownedBoxed.write_fresh fresh, fits.write _ _, bounded⟩
  | call value_eq => exact (notCall _ _ value_eq).elim
  | ctor value_eq => exact (notCtor _ _ value_eq).elim

/-- The `let` site of the counted route at a value that is neither a call nor a constructor, at
the facts of `OwnedFlow.Holds` (`OwnedFlow.Holds.otherLetStep`; such a value has no call
precondition). -/
theorem OwnedFlow.Holds.otherLetSite {signature : Name → Option (List Bool × Nat)}
    {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {stripped : Option (CertiLean.Runtime.State → Prop)}
    {declaration : LetDecl .impure} {next : Code .impure}
    (notCall : ∀ callee arguments, declaration.value ≠ .fap callee arguments)
    (notCtor : ∀ info arguments, declaration.value ≠ .ctor info arguments) :
    CountedLetSite primitives pre
      (some (OwnedFlow.Holds signature context frame (.let declaration next)))
      (some (OwnedFlow.Holds signature context frame next)) stripped declaration := by
  have step := OwnedFlow.Holds.otherLetStep (signature := signature) (context := context)
    (frame := frame)
    (primitives := primitives) (next := next) notCall notCtor
  unfold CountedLetSite
  split
  · exact (notCtor _ _ ‹_›).elim
  · exact step
  · exact step
  · exact step
  · exact ⟨step, fun _ _ found => (notCall _ _ found).elim⟩

/-- **The `let` site at the facts of the owned-locals flow, at every value.** A `let` with
`OwnedFlow.Holds` steps to `Holds` of the code after it (`OwnedFlow.Holds.letStep`) and, at a
constructor, to `Holds` of the code after the front chain of stores (`OwnedFlow.Holds.strip`),
which every store keeps (`scalarSetKeeps`, `usizeSetKeeps`); a call has `pre` at its states
(`callPre`). The premises are those of `letStep`: the call relation of `primitives` keeps the
ownership contract (`contract`), the arguments at object positions are boxed (`boxed`), the result
local of a call of a name of `signature` has no object type in `context` unless `objects` gives the
callee an object result (`resultScalar`), and a constructor's arguments are locals of object type
in `context` (`objectTypes`). -/
theorem OwnedFlow.Holds.letSite {signature : Name → Option (List Bool × Nat)}
    {frame : List CertiLean.Runtime.Value} {objects : Name → List Bool × Bool}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {context : Direct.Context} {declaration : LetDecl .impure} {next : Code .impure}
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (boxed : ∀ ⦃state : CertiLean.Runtime.State⦄,
      OwnedFlow.Holds signature context frame (.let declaration next) state →
      ∀ callee arguments values, declaration.value = .fap callee arguments →
        EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values →
          CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (resultScalar : ∀ callee arguments, declaration.value = .fap callee arguments →
      (signature callee).isSome = true → (objects callee).2 = false →
        ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ info arguments, declaration.value = .ctor info arguments →
      ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
        ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    (callPre : ∀ callee arguments, declaration.value = .fap callee arguments →
      ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        OwnedFlow.Holds signature context frame (.let declaration next) source →
          EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
            pre callee values source) :
    CountedLetSite primitives pre
      (some (OwnedFlow.Holds signature context frame (.let declaration next)))
      (some (OwnedFlow.Holds signature context frame next))
      (some
        (OwnedFlow.Holds signature context frame (ScalarSetChain.strip declaration.fvarId next)))
      declaration := by
  have step : CountedLetStep primitives
      (some (OwnedFlow.Holds signature context frame (.let declaration next)))
      (some (OwnedFlow.Holds signature context frame next)) declaration :=
    fun _ _ _ holds evaluation =>
      holds.letStep contract (boxed holds) resultScalar objectTypes evaluation
  unfold CountedLetSite
  split
  · exact ⟨step, fun _ _ _ holds evaluation => (step holds evaluation).strip _,
      fun holds store => OwnedFlow.Holds.scalarSetKeeps holds store,
      fun holds store => OwnedFlow.Holds.usizeSetKeeps holds store⟩
  · exact step
  · exact step
  · exact step
  · exact ⟨step, callPre⟩

/-- **The owned-locals flow gives the sites of the counted route.** At the facts
`fun code => some (OwnedFlow.Holds signature context frame code)`, for every code, context, frame
and `drops`, every `inc`, persistent `inc`, `cases` arm, nonpersistent `dec` and `let` of a
`CountedSuffix` of `code` meets `CountedSites` (the `dec` at `bigs = false`, ending in the fact of
the code after it, `CountedDropReady.of_decrementReady`; a read `let` by
`OwnedFlow.Holds.otherLetSite`, every other `let` by `OwnedFlow.Holds.letSite`), under the laws
`KeepsDecrement` and `KeepsRelease` of `good` and, at the `let`s of the suffixes, the premises of
`letSite`. -/
theorem CountedSites.of_ownedFlow {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {drops : Bool} {signature : Name → Option (List Bool × Nat)}
    {frame : List CertiLean.Runtime.Value} {objects : Name → List Bool × Bool}
    {context : Direct.Context} {code : Code .impure}
    (keepsDecrement : KeepsDecrement good) (keepsRelease : KeepsRelease good)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (boxed : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          OwnedFlow.Holds signature context frame (.let declaration next) state →
          ∀ callee arguments values, declaration.value = .fap callee arguments →
            EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values →
              CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (resultScalar : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ callee arguments, declaration.value = .fap callee arguments →
          (signature callee).isSome = true → (objects callee).2 = false →
            ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ info arguments, declaration.value = .ctor info arguments →
          ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
            ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    (callPre : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ callee arguments, declaration.value = .fap callee arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            OwnedFlow.Holds signature context frame (.let declaration next) source →
              EvalArgs (CertiLean.Runtime.model primitives) source arguments.toList values →
                pre callee values source) :
    CountedSites projectionIds good primitives pre drops false
      (fun code => some (OwnedFlow.Holds signature context frame code)) code where
  lets {declaration _} found := by
    by_cases reads : ReadLet declaration.value
    · exact OwnedFlow.Holds.otherLetSite
        (fun _ _ value_eq => by rw [value_eq] at reads; exact reads)
        fun _ _ value_eq => by rw [value_eq] at reads; exact reads
    · exact OwnedFlow.Holds.letSite contract (boxed found) (resultScalar found)
        (objectTypes found) (callPre found)
  incs _ _ _ _ holds read step := OwnedFlow.Holds.increment holds read step
  persistentIncs _ _ holds := OwnedFlow.Holds.persistentIncrement holds
  arms _ _ member _ holds := OwnedFlow.Holds.alternative holds member
  decs _ _ _ _ _ _ _ _ :=
    CountedDropReady.of_decrementReady keepsDecrement keepsRelease
      (fun holds => by
        obtain ⟨rfl, rfl, _⟩ := OwnedFlow.Holds.dec_eq holds
        exact OwnedFlow.Holds.decrementReady holds)
      fun holds read step => by
        obtain ⟨rfl, rfl, recheck⟩ := OwnedFlow.Holds.dec_eq holds
        exact OwnedFlow.Holds.decrement (recheck _) read step

/-- The premises of `CountedSites.of_ownedFlow` at the `let`s hold at every code without `let`s
(no `CountedSuffix` of it is a `let`, `CountedSuffix.countedLets_subset`); for example at the code
`dec x; return x`, whose `dec` may free the object of `x`, for every ownership contract. -/
example {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {signature : Name → Option (List Bool × Nat)} {frame : List CertiLean.Runtime.Value}
    {objects : Name → List Bool × Bool} {context : Direct.Context} {objectId : FVarId}
    (keepsDecrement : KeepsDecrement good) (keepsRelease : KeepsRelease good)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call) :
    CountedSites projectionIds good primitives pre true false
      (fun code => some (OwnedFlow.Holds signature context frame code))
      (.dec objectId 1 true false none (.return objectId)) := by
  have noLet : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix (.dec objectId 1 true false none (.return objectId))
        (.let declaration next) → False := fun {declaration _} suffix => by
    have member := suffix.countedLets_subset (declaration := declaration)
      (by simp [ContractLine.countedLets])
    simp [ContractLine.countedLets] at member
  exact CountedSites.of_ownedFlow (context := context) keepsDecrement keepsRelease contract
    (fun found => (noLet found).elim) (fun found => (noLet found).elim)
    (fun found => (noLet found).elim) fun found => (noLet found).elim

end CertiLean.CompCert.V318.Concrete.Runtime
