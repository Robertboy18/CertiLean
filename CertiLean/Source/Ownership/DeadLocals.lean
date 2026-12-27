/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.ElimDead.Primitive
public import CertiLean.Source.Ownership.Final

import all Lean.Compiler.LCNF.Basic

/-!
# Runs that read no dead local

`ReadsIn live jumps code`: every local that `code` reads is `live`, and every join point that it
jumps to is in `jumps`, through the bodies of its join points and the alternatives of its
`cases`; `ArgReadsIn` and `LetValueReadsIn` are the same for one argument and one let value.

`Exec.agreesOn_dead`: such code runs from two states that agree on `live` (`State.AgreesOn`: the
same heap, the same allocation frontier and the same value at every live local) to results that
agree on `live` (`ExecResult.AgreesOn`): whenever it runs from the first state, it runs from the
second one. The join environment must give every join point in `jumps` a body with the same
property. The theorem holds for every program and every pair of agreeing states.

`codeReadsOnly live jumps code` checks `ReadsIn` for Boolean predicates: `ReadsIn.of_codeReadsOnly`
gives `ReadsIn` for every pair of predicates that hold where the two Boolean ones accept.

The let primitives of `Primitives` are arbitrary relations: `Primitives.LetObservation` asks
that each of them maps agreeing states to agreeing states with the same value (`Observes`), as
`Primitives.ReferenceEffectObservation` asks of `dec` and `del`. Constructor allocation, the
projections and `isShared` are concrete in `model` and need no law (`State.AgreesOn.evalLet`);
the concrete literal, boxing and unboxing relations satisfy the law (`LiteralEvaluation.observes`,
`BoxEvaluation.observes`, `UnboxEvaluation.observes`). So do the modeled externs, which read
their arguments from the heap and change only the heap and the allocation frontier
(`Source.Model.Prim.observes`), and with them every let primitive of `Source.Model.prims`
(`Source.Model.prims_letObservation`), and with the concrete partial applications
(`closurePartialApply.observes`, `Primitives.LetObservation.withPartialApply`) and the closed
calls of a program (`closedCall_observes`, `Primitives.LetObservation.closeCalls`).
-/

@[expose] public section

namespace CertiLean

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/-- An argument reads only `live` locals: a local argument is `live`, the erased one reads none. -/
def ArgReadsIn (live : FVarId → Prop) : Arg .impure → Prop
  | .erased => True
  | .fvar fvarId => live fvarId

/-- A let value reads only `live` locals: its closure, object and argument locals are `live`. -/
def LetValueReadsIn (live : FVarId → Prop) : LetValue .impure → Prop
  | .lit _
  | .erased =>
      True
  | .proj _ _ _ _
  | .const _ _ _ _ =>
      True
  | .fvar fvarId args =>
      live fvarId ∧ ∀ arg ∈ args.toList, ArgReadsIn live arg
  | .ctor _ args
  | .fap _ args
  | .pap _ args =>
      ∀ arg ∈ args.toList, ArgReadsIn live arg
  | .oproj _ fvarId
  | .uproj _ fvarId
  | .sproj _ _ fvarId
  | .reset _ fvarId
  | .box _ fvarId
  | .unbox fvarId
  | .isShared fvarId =>
      live fvarId
  | .reuse fvarId _ _ args =>
      live fvarId ∧ ∀ arg ∈ args.toList, ArgReadsIn live arg

/--
Code reads only `live` locals and jumps only to join points in `jumps`: the let values, the
updated objects and stored values, the counted and deleted locals, the discriminants, the
returned locals and the jump arguments are `live`, through the bodies of the join points and the
alternatives of `cases`.
-/
inductive ReadsIn (live jumps : FVarId → Prop) : Code .impure → Prop where
  | letStep {decl : LetDecl .impure} {next : Code .impure} :
      LetValueReadsIn live decl.value → ReadsIn live jumps next →
      ReadsIn live jumps (.let decl next)
  | joinPoint {decl : FunDecl .impure} {next : Code .impure} :
      ReadsIn live jumps decl.value → ReadsIn live jumps next →
      ReadsIn live jumps (.jp decl next)
  | jump {fvarId : FVarId} {args : Array (Arg .impure)} :
      jumps fvarId → (∀ arg ∈ args.toList, ArgReadsIn live arg) →
      ReadsIn live jumps (.jmp fvarId args)
  | cases {cases : Cases .impure} :
      live cases.discr →
      (∀ alt ∈ cases.alts.toList, ReadsIn live jumps alt.getCode) →
      ReadsIn live jumps (.cases cases)
  | «return» {fvarId : FVarId} :
      live fvarId → ReadsIn live jumps (.return fvarId)
  | unreachable {type : Expr} :
      ReadsIn live jumps (.unreach type)
  | objectSet {fvarId : FVarId} {index : Nat} {arg : Arg .impure} {next : Code .impure} :
      live fvarId → ArgReadsIn live arg → ReadsIn live jumps next →
      ReadsIn live jumps (.oset fvarId index arg next)
  | usizeSet {fvarId valueId : FVarId} {index : Nat} {next : Code .impure} :
      live fvarId → live valueId → ReadsIn live jumps next →
      ReadsIn live jumps (.uset fvarId index valueId next)
  | scalarSet {fvarId valueId : FVarId} {index offset : Nat} {type : Expr}
      {next : Code .impure} :
      live fvarId → live valueId → ReadsIn live jumps next →
      ReadsIn live jumps (.sset fvarId index offset valueId type next)
  | setTag {fvarId : FVarId} {tag : Nat} {next : Code .impure} :
      live fvarId → ReadsIn live jumps next →
      ReadsIn live jumps (.setTag fvarId tag next)
  | increment {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} :
      live fvarId → ReadsIn live jumps next →
      ReadsIn live jumps (.inc fvarId count check persistent next)
  | decrement {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} :
      live fvarId → ReadsIn live jumps next →
      ReadsIn live jumps (.dec fvarId count check persistent objects next)
  | delete {fvarId : FVarId} {next : Code .impure} :
      live fvarId → ReadsIn live jumps next →
      ReadsIn live jumps (.del fvarId next)

/--
Two execution results agree on `live`: both return the same value, or both reach
`unreachable`, in states that agree on `live`.
-/
inductive ExecResult.AgreesOn {primitives : Primitives} (live : FVarId → Prop) :
    ExecResult (model primitives) → ExecResult (model primitives) → Prop where
  | returned {value : Value} {left right : State} :
      State.AgreesOn live left right →
      @ExecResult.AgreesOn primitives live (.returned value left) (.returned value right)
  | unreachable {left right : State} :
      State.AgreesOn live left right →
      @ExecResult.AgreesOn primitives live (.unreachable left) (.unreachable right)

/--
A state relation with a result value maps states that agree on any live-local predicate to
states that agree on it, with the same value.
-/
def Observes (step : State → State → Value → Prop) : Prop :=
  ∀ ⦃live : FVarId → Prop⦄ ⦃left right left' : State⦄ ⦃result : Value⦄,
    State.AgreesOn live left right → step left left' result →
      ∃ right', step right right' result ∧ State.AgreesOn live left' right'

/--
Observation laws of the let primitives: literals, calls, partial and closure applications,
`reset`, `reuse`, boxing and unboxing map agreeing states to agreeing states with the same value
(`Observes`). Constructor allocation, the projections and `isShared` are concrete in `model` and
need no law.
-/
structure Primitives.LetObservation (primitives : Primitives) : Prop where
  literal : ∀ literal, Observes (primitives.literal literal)
  call : ∀ name values, Observes (primitives.call name values)
  partialApply : ∀ name values, Observes (primitives.partialApply name values)
  applyClosure : ∀ closure values, Observes (primitives.applyClosure closure values)
  reset : ∀ fields object, Observes (primitives.reset fields object)
  reuse : ∀ object info update values, Observes (primitives.reuse object info update values)
  box : ∀ type value, Observes (primitives.box type value)
  unbox : ∀ type value, Observes (primitives.unbox type value)

/-- The concrete reference effects keep the let primitives and their observation laws. -/
theorem Primitives.LetObservation.withConcreteReferenceEffects {primitives : Primitives}
    (hlets : primitives.LetObservation) :
    primitives.withConcreteReferenceEffects.LetObservation :=
  ⟨hlets.literal, hlets.call, hlets.partialApply, hlets.applyClosure, hlets.reset,
    hlets.reuse, hlets.box, hlets.unbox⟩

/-- An argument that reads only live locals evaluates to the same value in agreeing states. -/
theorem State.AgreesOn.evalArg {primitives : Primitives} {live : FVarId → Prop}
    {left right : State} {arg : Arg .impure} {value : (model primitives).Value}
    (hstates : State.AgreesOn live left right) (hreads : ArgReadsIn live arg)
    (heval : EvalArg (model primitives) left arg value) :
    EvalArg (model primitives) right arg value := by
  cases heval with
  | erased => exact .erased
  | fvar hread => exact .fvar ((hstates.read_eq _ hreads).symm.trans hread)

/-- Arguments that read only live locals evaluate to the same values in agreeing states. -/
theorem State.AgreesOn.evalArgs {primitives : Primitives} {live : FVarId → Prop}
    {left right : State} {args : List (Arg .impure)} {values : List (model primitives).Value}
    (hstates : State.AgreesOn live left right) (hreads : ∀ arg ∈ args, ArgReadsIn live arg)
    (heval : EvalArgs (model primitives) left args values) :
    EvalArgs (model primitives) right args values := by
  induction heval with
  | nil => exact .nil
  | cons harg _ ih =>
      exact .cons (hstates.evalArg (hreads _ List.mem_cons_self) harg)
        (ih fun arg hmem => hreads arg (List.mem_cons_of_mem _ hmem))

/-- The case tag of a value is the same in agreeing states: it reads only the heap. -/
theorem State.AgreesOn.caseTag?_eq {live : FVarId → Prop} {left right : State}
    (hstates : State.AgreesOn live left right) (value : Value) :
    value.caseTag? left = value.caseTag? right := by
  cases value with
  | heap address =>
      change (left.heap address).map (·.header.tag) = (right.heap address).map (·.header.tag)
      rw [hstates.heap_eq]
  | tagged _ => rfl
  | scalar _ => rfl

/-- Allocating the same object in agreeing states gives agreeing states and the same address. -/
theorem State.AgreesOn.allocate {live : FVarId → Prop} {left right : State}
    (hstates : State.AgreesOn live left right) (object : HeapObject) :
    State.AgreesOn live (left.allocate object).1 (right.allocate object).1 ∧
      (left.allocate object).2 = (right.allocate object).2 := by
  refine ⟨{ heap_eq := ?_, next_eq := ?_, read_eq := hstates.read_eq }, ?_⟩ <;>
    simp only [State.allocate, hstates.heap_eq, hstates.next_eq]

/-- A constructor allocation in agreeing states gives agreeing states and the same value. -/
theorem State.AgreesOn.constructorAllocation {live : FVarId → Prop}
    {left right left' : State} {info : CtorInfo} {fields : List Value} {result : Value}
    (hstates : State.AgreesOn live left right)
    (halloc : ConstructorAllocation info fields left left' result) :
    ∃ right', ConstructorAllocation info fields right right' result ∧
      State.AgreesOn live left' right' := by
  rw [ConstructorAllocation.iff_constructorAllocation_eq] at halloc
  have hpair :
      State.AgreesOn live (left.constructorAllocation info fields).1
          (right.constructorAllocation info fields).1 ∧
        (left.constructorAllocation info fields).2 =
          (right.constructorAllocation info fields).2 := by
    unfold State.constructorAllocation
    split
    · exact ⟨hstates, rfl⟩
    · exact hstates.allocate _
  rw [halloc] at hpair
  exact ⟨(right.constructorAllocation info fields).1,
    ConstructorAllocation.iff_constructorAllocation_eq.mpr (Prod.ext rfl hpair.2.symm), hpair.1⟩

/--
A let value that reads only live locals evaluates in agreeing states to the same value and to
agreeing states, given the observation laws of the let primitives.
-/
theorem State.AgreesOn.evalLet {primitives : Primitives} {live : FVarId → Prop}
    (hlets : primitives.LetObservation) {left right left' : (model primitives).State} {type : Expr}
    {value : LetValue .impure} {result : (model primitives).Value}
    (hstates : State.AgreesOn live left right) (hreads : LetValueReadsIn live value)
    (heval : EvalLet (model primitives) left type value left' result) :
    ∃ right', EvalLet (model primitives) right type value right' result ∧
      State.AgreesOn live left' right' := by
  cases heval with
  | literal hliteral =>
      obtain ⟨right', hright, hagree⟩ := hlets.literal _ hstates hliteral
      exact ⟨right', .literal hright, hagree⟩
  | erased => exact ⟨right, .erased, hstates⟩
  | closureApply hfn hargs happly =>
      obtain ⟨hfnReads, hargsReads⟩ := hreads
      obtain ⟨right', hright, hagree⟩ := hlets.applyClosure _ _ hstates happly
      exact ⟨right', .closureApply ((hstates.read_eq _ hfnReads).symm.trans hfn)
        (hstates.evalArgs hargsReads hargs) hright, hagree⟩
  | constructor hargs halloc =>
      obtain ⟨right', hright, hagree⟩ := hstates.constructorAllocation halloc
      exact ⟨right', .constructor (hstates.evalArgs hreads hargs) hright, hagree⟩
  | objectProjection hobject hproj =>
      have hsame := ObjectProjection.preservesState hproj
      subst hsame
      exact ⟨_, .objectProjection ((hstates.read_eq _ hreads).symm.trans hobject)
        (ObjectProjection.transportHeap hstates.heap_eq hproj), hstates⟩
  | usizeProjection hobject hproj =>
      have hsame := USizeProjection.preservesState hproj
      subst hsame
      exact ⟨_, .usizeProjection ((hstates.read_eq _ hreads).symm.trans hobject)
        (USizeProjection.transportHeap hstates.heap_eq hproj), hstates⟩
  | scalarProjection hobject hproj =>
      have hsame := ScalarProjection.preservesState hproj
      subst hsame
      exact ⟨_, .scalarProjection ((hstates.read_eq _ hreads).symm.trans hobject)
        (ScalarProjection.transportHeap hstates.heap_eq hproj), hstates⟩
  | fullApply hargs hcall =>
      obtain ⟨right', hright, hagree⟩ := hlets.call _ _ hstates hcall
      exact ⟨right', .fullApply (hstates.evalArgs hreads hargs) hright, hagree⟩
  | partialApply hargs hpartial =>
      obtain ⟨right', hright, hagree⟩ := hlets.partialApply _ _ hstates hpartial
      exact ⟨right', .partialApply (hstates.evalArgs hreads hargs) hright, hagree⟩
  | reset hobject hreset =>
      obtain ⟨right', hright, hagree⟩ := hlets.reset _ _ hstates hreset
      exact ⟨right', .reset ((hstates.read_eq _ hreads).symm.trans hobject) hright, hagree⟩
  | reuse hobject hargs hreuse =>
      obtain ⟨hobjectReads, hargsReads⟩ := hreads
      obtain ⟨right', hright, hagree⟩ := hlets.reuse _ _ _ _ hstates hreuse
      exact ⟨right', .reuse ((hstates.read_eq _ hobjectReads).symm.trans hobject)
        (hstates.evalArgs hargsReads hargs) hright, hagree⟩
  | box hvalue hbox =>
      obtain ⟨right', hright, hagree⟩ := hlets.box _ _ hstates hbox
      exact ⟨right', .box ((hstates.read_eq _ hreads).symm.trans hvalue) hright, hagree⟩
  | unbox hvalue hunbox =>
      obtain ⟨right', hright, hagree⟩ := hlets.unbox _ _ hstates hunbox
      exact ⟨right', .unbox ((hstates.read_eq _ hreads).symm.trans hvalue) hright, hagree⟩
  | isShared hvalue hshared =>
      have hsame := IsShared.preservesState hshared
      subst hsame
      exact ⟨_, .isShared ((hstates.read_eq _ hreads).symm.trans hvalue)
        (IsShared.transportHeap hstates.heap_eq hshared), hstates⟩

/-- The concrete literal relation observes agreeing states. -/
theorem LiteralEvaluation.observes (limits : RuntimeLimits) (literal : LitValue) :
    Observes (LiteralEvaluation limits literal) := by
  intro live left right left' result hstates hliteral
  cases hliteral with
  | natImmediate hsmall => exact ⟨right, .natImmediate hsmall, hstates⟩
  | natMPZ hlarge =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .natMPZ hlarge, (hstates.allocate _).1⟩
  | string =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .string, (hstates.allocate _).1⟩
  | uint8 | uint16 | uint32 | uint64 | usize => exact ⟨right, by constructor, hstates⟩

/-- The concrete boxing relation observes agreeing states. -/
theorem BoxEvaluation.observes (byteOrder : ByteOrder) (type : Expr) (value : Value) :
    Observes (BoxEvaluation byteOrder type value) := by
  intro live left right left' result hstates hbox
  cases hbox with
  | uint8 | uint16 | uint32 => exact ⟨right, by constructor, hstates⟩
  | uint64 =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .uint64, (hstates.allocate _).1⟩
  | usize =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .usize, (hstates.allocate _).1⟩
  | float =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .float, (hstates.allocate _).1⟩
  | float32 =>
      rw [(hstates.allocate _).2]
      exact ⟨_, .float32, (hstates.allocate _).1⟩

/-- The concrete unboxing relation observes agreeing states: it keeps the state. -/
theorem UnboxEvaluation.observes (byteOrder : ByteOrder) (type : Expr) (value : Value) :
    Observes (UnboxEvaluation byteOrder type value) := by
  intro live left right left' result hstates hunbox
  have hsame := UnboxEvaluation.preservesState hunbox
  subst hsame
  refine ⟨right, UnboxEvaluation.transport_heap hunbox ?_, hstates⟩
  intro address object hlookup
  rw [← hstates.heap_eq]
  exact hlookup

/--
**Code that reads no dead local runs alike from states that agree on the live locals.** When
`code` reads only `live` locals and jumps only to join points in `jumps`, whose bodies in `joins`
do the same, a run of `code` from `left` gives a run from every state `right` that agrees with
`left` on `live`, to a result that agrees on `live`. The let primitives and the reference effects
must observe agreeing states (`Primitives.LetObservation`,
`Primitives.ReferenceEffectObservation`). This holds for every program.
-/
theorem Exec.agreesOn_dead {primitives : Primitives} {live jumps : FVarId → Prop}
    (hlets : primitives.LetObservation) (hrefs : primitives.ReferenceEffectObservation)
    {joins : JoinEnv} {left : (model primitives).State} {code : Code .impure}
    {result : ExecResult (model primitives)}
    (hrun : Exec (model primitives) joins left code result)
    (hjoins :
      ∀ fvarId decl, jumps fvarId → joins fvarId = some decl → ReadsIn live jumps decl.value)
    (hcode : ReadsIn live jumps code) {right : State}
    (hagree : State.AgreesOn live left right) :
    ∃ result', Exec (model primitives) joins right code result' ∧
      ExecResult.AgreesOn live result result' := by
  revert hjoins hcode right hagree
  induction hrun with
  | letStep hvalue hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | letStep hletReads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.evalLet hlets hletReads hvalue
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads (hagree'.write _ _)
          exact ⟨result', .letStep hright hrun, hresult⟩
  | joinPoint hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | joinPoint hdecl hnextReads =>
          obtain ⟨result', hrun, hresult⟩ := ih (by
            intro fvarId decl' hjump hlookup
            simp only [JoinEnv.insert] at hlookup
            split at hlookup
            · cases hlookup
              exact hdecl
            · exact hjoins fvarId decl' hjump hlookup) hnextReads hagree
          exact ⟨result', .joinPoint hrun, hresult⟩
  | jump hjoin hargs hbind hbody ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | jump hjump hreads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.bindParams primitives
            ((Source.Ownership.Invariant.bindParams_model primitives
              primitives.withConcreteBoxing _ _ _).symm.trans hbind)
          obtain ⟨result', hrun, hresult⟩ := ih hjoins (hjoins _ _ hjump hjoin) hagree'
          exact ⟨result', .jump hjoin (hagree.evalArgs hreads hargs)
            ((Source.Ownership.Invariant.bindParams_model primitives
              primitives.withConcreteBoxing _ _ _).trans hright) hrun, hresult⟩
  | cases hdiscr htag hselect hbody ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | cases hlive halts =>
          obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
          obtain ⟨result', hrun, hresult⟩ := ih hjoins (halts alt hmem) hagree
          exact ⟨result', .cases ((hagree.read_eq _ hlive).symm.trans hdiscr)
            ((Runtime.Value.readTag?_congr (hagree.caseTag?_eq _) _).symm.trans htag) hselect hrun,
            hresult⟩
  | «return» hvalue =>
      intro hjoins hcode right hagree
      cases hcode with
      | «return» hlive =>
          exact ⟨_, .return ((hagree.read_eq _ hlive).symm.trans hvalue), .returned hagree⟩
  | unreachable =>
      intro hjoins hcode right hagree
      exact ⟨_, .unreachable, .unreachable hagree⟩
  | objectSet hobject hvalue hset hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | objectSet hobjectReads hargReads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.objectSet hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .objectSet ((hagree.read_eq _ hobjectReads).symm.trans hobject)
            (hagree.evalArg hargReads hvalue) hright hrun, hresult⟩
  | usizeSet hobject hvalue hset hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | usizeSet hobjectReads hvalueReads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.usizeSet hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .usizeSet ((hagree.read_eq _ hobjectReads).symm.trans hobject)
            ((hagree.read_eq _ hvalueReads).symm.trans hvalue) hright hrun, hresult⟩
  | scalarSet hobject hvalue hset hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | scalarSet hobjectReads hvalueReads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.scalarSet hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .scalarSet ((hagree.read_eq _ hobjectReads).symm.trans hobject)
            ((hagree.read_eq _ hvalueReads).symm.trans hvalue) hright hrun, hresult⟩
  | setTag hobject hset hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | setTag hobjectReads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.setTag hset
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .setTag ((hagree.read_eq _ hobjectReads).symm.trans hobject)
            hright hrun, hresult⟩
  | increment hvalue hinc hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | increment hreads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hagree.increment hinc
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .increment ((hagree.read_eq _ hreads).symm.trans hvalue)
            hright hrun, hresult⟩
  | decrement hvalue hdec hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | decrement hreads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hrefs.decrement hagree hdec
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .decrement ((hagree.read_eq _ hreads).symm.trans hvalue)
            hright hrun, hresult⟩
  | delete hvalue hdelete hnext ih =>
      intro hjoins hcode right hagree
      cases hcode with
      | delete hreads hnextReads =>
          obtain ⟨right', hright, hagree'⟩ := hrefs.delete hagree hdelete
          obtain ⟨result', hrun, hresult⟩ := ih hjoins hnextReads hagree'
          exact ⟨result', .delete ((hagree.read_eq _ hreads).symm.trans hvalue)
            hright hrun, hresult⟩

/-! ## A check for `ReadsIn` -/

/-- Whether an argument reads only locals that `live` accepts (`ArgReadsIn`). -/
def argReadsOnly (live : FVarId → Bool) : Arg .impure → Bool
  | .erased => true
  | .fvar fvarId => live fvarId

/-- Whether a let value reads only locals that `live` accepts (`LetValueReadsIn`). -/
def letValueReadsOnly (live : FVarId → Bool) : LetValue .impure → Bool
  | .lit _
  | .erased =>
      true
  | .proj _ _ _ _
  | .const _ _ _ _ =>
      true
  | .fvar fvarId args =>
      live fvarId && args.toList.all (argReadsOnly live)
  | .ctor _ args
  | .fap _ args
  | .pap _ args =>
      args.toList.all (argReadsOnly live)
  | .oproj _ fvarId
  | .uproj _ fvarId
  | .sproj _ _ fvarId
  | .reset _ fvarId
  | .box _ fvarId
  | .unbox fvarId
  | .isShared fvarId =>
      live fvarId
  | .reuse fvarId _ _ args =>
      live fvarId && args.toList.all (argReadsOnly live)

mutual

/-- Whether code reads only locals that `live` accepts and jumps only to join points that `jumps`
accepts, through the bodies of its join points and the alternatives of its `cases`
(`ReadsIn.of_codeReadsOnly`); a local function declaration fails. -/
def codeReadsOnly (live jumps : FVarId → Bool) : Code .impure → Bool
  | .let decl next => letValueReadsOnly live decl.value && codeReadsOnly live jumps next
  | .jp ⟨_, _, _, _, value⟩ next =>
      codeReadsOnly live jumps value && codeReadsOnly live jumps next
  | .jmp fvarId args => jumps fvarId && args.toList.all (argReadsOnly live)
  | .cases (.mk _ _ discr alts) => live discr && altArrayReadsOnly live jumps alts
  | .return fvarId => live fvarId
  | .unreach _ => true
  | .oset fvarId _ arg next =>
      live fvarId && argReadsOnly live arg && codeReadsOnly live jumps next
  | .uset fvarId _ valueId next =>
      live fvarId && live valueId && codeReadsOnly live jumps next
  | .sset fvarId _ _ valueId _ next =>
      live fvarId && live valueId && codeReadsOnly live jumps next
  | .setTag fvarId _ next
  | .inc fvarId _ _ _ next
  | .dec fvarId _ _ _ _ next
  | .del fvarId next =>
      live fvarId && codeReadsOnly live jumps next
  | .fun .. => false

/-- Whether the arm of every alternative passes `codeReadsOnly`. -/
def altArrayReadsOnly (live jumps : FVarId → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListReadsOnly live jumps alts

/-- Whether the arm of every alternative of a list passes `codeReadsOnly`. -/
def altListReadsOnly (live jumps : FVarId → Bool) : List (Alt .impure) → Bool
  | [] => true
  | alt :: alts => altReadsOnly live jumps alt && altListReadsOnly live jumps alts

/-- Whether an alternative is not pure and its arm passes `codeReadsOnly`. -/
def altReadsOnly (live jumps : FVarId → Bool) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ code _ | .default code => codeReadsOnly live jumps code

end

/-- `argReadsOnly` is sound, for every predicate that holds where the check accepts. -/
theorem ArgReadsIn.of_argReadsOnly {live : FVarId → Prop} {liveB : FVarId → Bool}
    (hlive : ∀ y, liveB y = true → live y) :
    ∀ {arg : Arg .impure}, argReadsOnly liveB arg = true → ArgReadsIn live arg
  | .erased, _ => trivial
  | .fvar y, h => hlive y h

/-- `letValueReadsOnly` is sound, for every predicate that holds where the check accepts. -/
theorem LetValueReadsIn.of_letValueReadsOnly {live : FVarId → Prop} {liveB : FVarId → Bool}
    (hlive : ∀ y, liveB y = true → live y) :
    ∀ {value : LetValue .impure}, letValueReadsOnly liveB value = true →
      LetValueReadsIn live value
  | .lit _, _ | .erased, _ => trivial
  | .fvar _ _, h => by
      simp only [letValueReadsOnly, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨hlive _ h.1, fun arg harg => ArgReadsIn.of_argReadsOnly hlive (h.2 arg harg)⟩
  | .ctor .., h | .fap .., h | .pap .., h => by
      simp only [letValueReadsOnly, List.all_eq_true] at h
      exact fun arg harg => ArgReadsIn.of_argReadsOnly hlive (h arg harg)
  | .oproj .., h | .uproj .., h | .sproj .., h | .reset .., h | .box .., h | .unbox .., h
  | .isShared .., h => by
      simp only [letValueReadsOnly] at h
      exact hlive _ h
  | .reuse .., h => by
      simp only [letValueReadsOnly, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨hlive _ h.1, fun arg harg => ArgReadsIn.of_argReadsOnly hlive (h.2 arg harg)⟩

mutual

/-- **`codeReadsOnly` is sound.** For every program: when `codeReadsOnly liveB jumpsB code`
holds, `code` reads only locals in `live` and jumps only to join points in `jumps`
(`ReadsIn`), for all predicates `live` and `jumps` that hold where `liveB` and `jumpsB` accept. -/
theorem ReadsIn.of_codeReadsOnly {live jumps : FVarId → Prop} {liveB jumpsB : FVarId → Bool}
    (hlive : ∀ y, liveB y = true → live y) (hjumps : ∀ j, jumpsB j = true → jumps j) :
    ∀ {code : Code .impure}, codeReadsOnly liveB jumpsB code = true → ReadsIn live jumps code
  | .let _ _, h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .letStep (LetValueReadsIn.of_letValueReadsOnly hlive h.1)
        (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .jp ⟨_, _, _, _, _⟩ _, h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .joinPoint (ReadsIn.of_codeReadsOnly hlive hjumps h.1)
        (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .jmp _ _, h => by
      simp only [codeReadsOnly, Bool.and_eq_true, List.all_eq_true] at h
      exact .jump (hjumps _ h.1) fun arg harg => ArgReadsIn.of_argReadsOnly hlive (h.2 arg harg)
  | .cases (.mk _ _ _ ⟨_⟩), h => by
      simp only [codeReadsOnly, altArrayReadsOnly, Bool.and_eq_true] at h
      exact .cases (hlive _ h.1) (ReadsIn.of_altListReadsOnly hlive hjumps h.2)
  | .return _, h => by
      simp only [codeReadsOnly] at h
      exact .return (hlive _ h)
  | .unreach _, _ => .unreachable
  | .oset .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .objectSet (hlive _ h.1.1) (ArgReadsIn.of_argReadsOnly hlive h.1.2)
        (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .uset .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .usizeSet (hlive _ h.1.1) (hlive _ h.1.2) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .sset .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .scalarSet (hlive _ h.1.1) (hlive _ h.1.2) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .setTag .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .setTag (hlive _ h.1) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .inc .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .increment (hlive _ h.1) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .dec .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .decrement (hlive _ h.1) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .del .., h => by
      simp only [codeReadsOnly, Bool.and_eq_true] at h
      exact .delete (hlive _ h.1) (ReadsIn.of_codeReadsOnly hlive hjumps h.2)
  | .fun .., h => by simp [codeReadsOnly] at h

/-- The arm of every alternative of a list that passes `altListReadsOnly` reads only `live`
locals and jumps only to join points in `jumps`. -/
theorem ReadsIn.of_altListReadsOnly {live jumps : FVarId → Prop} {liveB jumpsB : FVarId → Bool}
    (hlive : ∀ y, liveB y = true → live y) (hjumps : ∀ j, jumpsB j = true → jumps j) :
    ∀ {alts : List (Alt .impure)}, altListReadsOnly liveB jumpsB alts = true →
      ∀ alt ∈ alts, ReadsIn live jumps alt.getCode
  | [], _ => fun _ member => nomatch member
  | _ :: _, h => by
      simp only [altListReadsOnly, Bool.and_eq_true] at h
      have hhead := ReadsIn.of_altReadsOnly hlive hjumps h.1
      have htail := ReadsIn.of_altListReadsOnly hlive hjumps h.2
      intro alt member
      rcases List.mem_cons.mp member with rfl | member
      · exact hhead
      · exact htail alt member

/-- The arm of an alternative that passes `altReadsOnly` reads only `live` locals and jumps only
to join points in `jumps`. -/
theorem ReadsIn.of_altReadsOnly {live jumps : FVarId → Prop} {liveB jumpsB : FVarId → Bool}
    (hlive : ∀ y, liveB y = true → live y) (hjumps : ∀ j, jumpsB j = true → jumps j) :
    ∀ {alt : Alt .impure}, altReadsOnly liveB jumpsB alt = true → ReadsIn live jumps alt.getCode
  | .alt .., h => by simp [altReadsOnly] at h
  | .ctorAlt _ code _, h => ReadsIn.of_codeReadsOnly (code := code) hlive hjumps h
  | .default code, h => ReadsIn.of_codeReadsOnly (code := code) hlive hjumps h

end

/-- A non-final decrement in agreeing states gives agreeing states. -/
theorem State.AgreesOn.decrementNonfinal {live : FVarId → Prop} {left right left' : State}
    {value : Value} {check persistent : Bool} {knownObjects : Option Nat}
    (hstates : State.AgreesOn live left right)
    (hstep : DecrementNonfinal value check persistent knownObjects left left') :
    ∃ right', DecrementNonfinal value check persistent knownObjects right right' ∧
      State.AgreesOn live left' right' := by
  cases hstep with
  | persistent => exact ⟨right, .persistent _ _ _ _, hstates⟩
  | taggedChecked => exact ⟨right, .taggedChecked _ _ _, hstates⟩
  | heap hlookup hdecrement =>
      rw [hstates.heap_eq] at hlookup
      exact ⟨_, .heap hlookup hdecrement, hstates.replaceObject _ _⟩

/-- The concrete partial application observes agreeing states: it allocates the same closure at
the same frontier. -/
theorem closurePartialApply.observes (globals : GlobalInfo) (function : Name)
    (fixedArgs : List Value) : Observes (closurePartialApply globals function fixedArgs) := by
  intro live left right left' result hstates happly
  obtain ⟨n, harity, hlength, hobjects, rfl, rfl⟩ := closurePartialApply_iff.mp happly
  refine ⟨(right.allocateClosure function n fixedArgs).1,
    closurePartialApply_iff.mpr ⟨n, harity, hlength, hobjects, rfl, by rw [hstates.next_eq]⟩,
    (hstates.allocate (HeapObject.initialClosure function n fixedArgs)).1⟩

/-- The concrete partial applications keep the observation laws of the let primitives. -/
theorem Primitives.LetObservation.withPartialApply {primitives : Primitives}
    (hlets : primitives.LetObservation) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).LetObservation :=
  ⟨hlets.literal, hlets.call, closurePartialApply.observes globals, hlets.applyClosure,
    hlets.reset, hlets.reuse, hlets.box, hlets.unbox⟩

/-- **A closed call observes agreeing states** when its primitive calls do: a body of the program
runs from the frame `Source.Model.enter`, which keeps only the heap and the allocation frontier,
and returns by `Source.Model.leave`, which puts back the locals of the caller. -/
theorem closedCall_observes {primitives : Primitives} {P : List (Decl .impure)}
    {prim : Source.CallRel (model primitives)} (hprim : ∀ name values, Observes (prim name values))
    (name : Name) (values : List Value) :
    Observes (Source.closedCall P prim Source.Model.enter Source.Model.leave name values) := by
  intro live left right left' result hstates hcall
  rcases Source.closedCall_cases hcall with
    hstep | ⟨d, hd, rfl, body, hval, s₀, s₁, hbind, hrun, rfl⟩
  · obtain ⟨right', hstep', hagree⟩ := hprim _ _ hstates hstep
    exact ⟨right', Source.closedCall_prim hstep', hagree⟩
  · have henter : Source.Model.enter left = Source.Model.enter right := by
      simp only [Source.Model.enter, hstates.heap_eq, hstates.next_eq]
    rw [henter] at hbind
    exact ⟨_, Source.closedCall_body hd hval hbind hrun,
      ⟨rfl, rfl, fun y hy => hstates.read_eq y hy⟩⟩

/-- The closed calls of a program and the concrete partial applications keep the observation laws
of the let primitives. -/
theorem Primitives.LetObservation.closeCallsAt {primitives : Primitives}
    (hlets : primitives.LetObservation) (globals : GlobalInfo) (P : List (Decl .impure)) :
    (primitives.closeCallsAt globals P).LetObservation :=
  ⟨hlets.literal, closedCall_observes hlets.call, closurePartialApply.observes globals,
    hlets.applyClosure, hlets.reset, hlets.reuse, hlets.box, hlets.unbox⟩

/-- `Primitives.LetObservation.closeCallsAt` at the arities of the declarations of the program. -/
theorem Primitives.LetObservation.closeCalls {primitives : Primitives}
    (hlets : primitives.LetObservation) (P : List (Decl .impure)) :
    (primitives.closeCalls P).LetObservation :=
  hlets.closeCallsAt (GlobalInfo.ofDecls P) P

end Runtime

namespace Source.Model

open CertiLean.Runtime

/-- A `Nat` representation reads only the heap. -/
theorem NatRep.of_heap_eq {s t : State} {n : Nat} {v : Value} (hheap : s.heap = t.heap)
    (h : NatRep s n v) : NatRep t n v := by
  unfold NatRep at h ⊢
  rwa [← hheap]

/-- An `Int` representation reads only the heap. -/
theorem IntRep.of_heap_eq {s t : State} {i : Int} {v : Value} (hheap : s.heap = t.heap)
    (h : IntRep s i v) : IntRep t i v := by
  unfold IntRep at h ⊢
  rwa [← hheap]

/-- The representations of the arguments of an `Int` extern read only the heap. -/
theorem IntReps.of_heap_eq {s t : State} {is : List Int} {vs : List Value}
    (hheap : s.heap = t.heap) (h : IntReps s is vs) : IntReps t is vs := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.of_heap_eq hheap) ih

/-- The result of `Int.ofNat` in agreeing states: the same value and agreeing states. -/
theorem IntOfNatResult.agreesOn {live : FVarId → Prop} {left right left' : State} {n : Nat}
    {v r : Value} (hstates : State.AgreesOn live left right)
    (h : IntOfNatResult left n v left' r) :
    ∃ right', IntOfNatResult right n v right' r ∧ State.AgreesOn live left' right' := by
  rcases h with ⟨range, rfl, rfl⟩ | ⟨low, high, rfl, rfl⟩
  · exact ⟨right, Or.inl ⟨range, rfl, rfl⟩, hstates⟩
  · rw [(hstates.allocate _).2]
    exact ⟨(right.allocate (HeapObject.initialMPZ n)).1, Or.inr ⟨low, high, rfl, rfl⟩,
      (hstates.allocate _).1⟩

/-- A built `Int` result in agreeing states: the same value and agreeing states. -/
theorem IntResult.agreesOn {live : FVarId → Prop} {left right left' : State} {i : Int}
    {r : Value} (hstates : State.AgreesOn live left right) (h : IntResult left i left' r) :
    ∃ right', IntResult right i right' r ∧ State.AgreesOn live left' right' := by
  rcases h with ⟨small, rfl, rfl⟩ | ⟨big, rfl, rfl⟩
  · exact ⟨right, Or.inl ⟨small, rfl, rfl⟩, hstates⟩
  · rw [(hstates.allocate _).2]
    exact ⟨(right.allocate (intObject i)).1, Or.inr ⟨big, rfl, rfl⟩, (hstates.allocate _).1⟩

/-- The result of an `Int` step in agreeing states: the same value and agreeing states. -/
theorem IntOp.Result.agreesOn {live : FVarId → Prop} {op : IntOp} {vs : List Value}
    {left right left' : State} {i : Int} {r : Value} (hstates : State.AgreesOn live left right)
    (h : op.Result vs left i left' r) :
    ∃ right', op.Result vs right i right' r ∧ State.AgreesOn live left' right' := by
  unfold IntOp.Result at h ⊢
  split at h
  · obtain ⟨rfl, step⟩ := h
    obtain ⟨right', step', hagree⟩ := hstates.increment step
    exact ⟨right', ⟨rfl, step'⟩, hagree⟩
  · exact IntResult.agreesOn hstates h

/-- The result of a `Nat.mod` step in agreeing states: the same value and agreeing states. -/
theorem NatModResult.agreesOn {live : FVarId → Prop} {va vb : Value}
    {left right left' : State} {n : Nat} {r : Value} (hstates : State.AgreesOn live left right)
    (h : NatModResult va vb left n left' r) :
    ∃ right', NatModResult va vb right n right' r ∧ State.AgreesOn live left' right' := by
  unfold NatModResult at h ⊢
  split at h
  · obtain ⟨rfl, step⟩ := h
    obtain ⟨right', step', hagree⟩ := hstates.increment step
    exact ⟨right', ⟨rfl, step'⟩, hagree⟩
  · exact LiteralEvaluation.observes _ _ hstates h

/-- The reference of `lean_nat_abs` in agreeing states: agreeing states. -/
theorem NatAbsKept.agreesOn {live : FVarId → Prop} {i : Int} {va : Value}
    {left right kept : State} (hstates : State.AgreesOn live left right)
    (h : NatAbsKept i va left kept) :
    ∃ keptRight, NatAbsKept i va right keptRight ∧ State.AgreesOn live kept keptRight := by
  cases va with
  | heap a =>
      change (if 0 ≤ i then ∃ s₁, Increment (.heap a) 1 true false left s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ kept else kept = left) at h
      show ∃ keptRight, (if 0 ≤ i then ∃ s₁, Increment (.heap a) 1 true false right s₁ ∧
        DecrementNonfinal (.heap a) true false none s₁ keptRight else keptRight = right) ∧
        State.AgreesOn live kept keptRight
      split at h
      · rename_i hi
        obtain ⟨s₁, increment, drop⟩ := h
        obtain ⟨r₁, increment', hagree₁⟩ := hstates.increment increment
        obtain ⟨r₂, drop', hagree₂⟩ := hagree₁.decrementNonfinal drop
        exact ⟨r₂, by simp only [hi, ↓reduceIte]; exact ⟨r₁, increment', drop'⟩, hagree₂⟩
      · rename_i hi
        subst h
        exact ⟨right, by simp only [hi, ↓reduceIte], hstates⟩
  | tagged _ | scalar _ =>
      change kept = left at h
      subst h
      exact ⟨right, rfl, hstates⟩

/-- **The modeled externs observe agreeing states.** Every step of `Prim` reads its arguments
from the heap (`NatRep`, `IntRep`) and changes only the heap and the allocation frontier: from a
state that agrees with the start state on any live-local predicate it steps to the same value and
a state that agrees with the result. -/
theorem Prim.observes (name : Name) (values : List Value) : Observes (Prim name values) := by
  intro live left right left' result hstates h
  have hheap := hstates.heap_eq
  induction h generalizing right with
  | natAdd ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natAdd (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natSub ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natSub (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natMul ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natMul (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natDecEq ha hb => exact ⟨right, .natDecEq (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | natDecLt ha hb => exact ⟨right, .natDecLt (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | natDecLe ha hb => exact ⟨right, .natDecLe (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | intDecEq ha hb => exact ⟨right, .intDecEq (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | intDecLt ha hb => exact ⟨right, .intDecLt (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | intDecLe ha hb => exact ⟨right, .intDecLe (ha.of_heap_eq hheap) (hb.of_heap_eq hheap), hstates⟩
  | intOfNat ha hr =>
      obtain ⟨right', hr', hagree⟩ := IntOfNatResult.agreesOn hstates hr
      exact ⟨right', .intOfNat (ha.of_heap_eq hheap) hr', hagree⟩
  | intArith reps eval hr =>
      obtain ⟨right', hr', hagree⟩ := IntOp.Result.agreesOn hstates hr
      exact ⟨right', .intArith (reps.of_heap_eq hheap) eval hr', hagree⟩
  | usizeToNat small => exact ⟨right, .usizeToNat small, hstates⟩
  | uint64ToNat small => exact ⟨right, .uint64ToNat small, hstates⟩
  | @objTagNat _ _ value _ tag =>
      refine ⟨right, .objTagNat ?_, hstates⟩
      cases value <;> simpa only [objectTag?, ← hheap] using tag
  | uintToNat named word => exact ⟨right, .uintToNat named word, hstates⟩
  | uintOfNat named small => exact ⟨right, .uintOfNat named small, hstates⟩
  | intOfInt named small => exact ⟨right, .intOfInt named small, hstates⟩
  | uintOfBitVec named small => exact ⟨right, .uintOfBitVec named small, hstates⟩
  | row hrow => exact ⟨right, .row hrow, hstates⟩
  | cAlias named ne _ ih =>
      obtain ⟨right', h', hagree⟩ := ih hstates hheap
      exact ⟨right', .cAlias named ne h', hagree⟩
  | natDiv ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natDiv (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natLand ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natLand (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natLor ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natLor (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natXor ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natXor (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | natShiftRight ha hb guard hr =>
      obtain ⟨right', hr', hagree⟩ := LiteralEvaluation.observes _ _ hstates hr
      exact ⟨right', .natShiftRight (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) guard hr', hagree⟩
  | natMod ha hb hr =>
      obtain ⟨right', hr', hagree⟩ := NatModResult.agreesOn hstates hr
      exact ⟨right', .natMod (ha.of_heap_eq hheap) (hb.of_heap_eq hheap) hr', hagree⟩
  | intNatAbs ha hk hr =>
      obtain ⟨kept', hk', hagree₁⟩ := NatAbsKept.agreesOn hstates hk
      obtain ⟨right', hr', hagree₂⟩ := LiteralEvaluation.observes _ _ hagree₁ hr
      exact ⟨right', .intNatAbs (ha.of_heap_eq hheap) hk' hr', hagree₂⟩

/-- **The let primitives of `prims` observe agreeing states**, for every program: the literal,
boxing and unboxing relations are the concrete ones (`LiteralEvaluation.observes`,
`BoxEvaluation.observes`, `UnboxEvaluation.observes`), the calls are the modeled externs
(`Prim.observes`), and the partial and closure applications, `reset` and `reuse` are empty. -/
theorem prims_letObservation : prims.LetObservation where
  literal := LiteralEvaluation.observes _
  call := Prim.observes
  partialApply _ _ _ _ _ _ _ _ hpartial := False.elim hpartial
  applyClosure _ _ _ _ _ _ _ _ happly := False.elim happly
  reset _ _ _ _ _ _ _ _ hreset := False.elim hreset
  reuse _ _ _ _ _ _ _ _ _ _ hreuse := False.elim hreuse
  box := BoxEvaluation.observes _
  unbox := UnboxEvaluation.observes _

end Source.Model

end CertiLean
