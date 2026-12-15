/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.NatCompare
import CertiLean.Source.Ownership.Enter

/-!
# The classes of the source model's externs

`OwningCall.closedShaped` takes calls of functions outside the program, each with a class
(`CallClass`) whose premise (`CallPremise`) holds. This module proves these premises for the
externs of the source model (`Source.Model.prims` on both sides) of the families below, at every
list of argument values, and `OwningCall.closedShaped` under the source model:

* `NumberDomain.rep_counted`: a value that represents a number (`NumberDomain.Rep`) in the
  logical state represents it in every related counted state (`Rel`) in which its object is
  present.
* `NatComparison.prim_of_rep`: the step of a `Nat` or `Int` comparison on two represented numbers.
* `Prim.row_inv`: every step of an extern with a header row (`rowNames`) keeps the state and
  returns the row call of its arguments.
* `CallPremise.ofSteps`: a call whose steps keep the state, return no heap reference and are steps
  from every state meets the premises of `persistent` and of `tagged`.
* `ModelClass`: the families with their classes: the `Nat` and `Int` comparisons, the externs
  with a header row and the `ofNat`, `ofInt` and `ofBitVec` conversions (unboxed results,
  `persistent`), and the `toNat` conversions (tagged results, `tagged`).
* `ModelClass.premise`: every extern of `ModelClass` meets `CallPremise` of its class. So the
  premise `hclass` of `OwningCall.closedShaped` holds under the source model for every
  assignment of classes that `ModelClass` admits.
* `ModelClass.step_inv`, `ModelClass.closedCall_inv`: every step of an extern of `ModelClass`,
  and so every closed call of a function with a class when no declaration of the program has one,
  keeps the state and returns no heap reference.
* `signature_decl`: a function with borrow flags in the checker's `signature` and without a class is
  a declaration of the program when every function that the witness imports has a class.
* `OwningCall.closedModel`: `OwningCall.closedShaped` under the source model for every program whose
  declarations are no primitives of the model and whose witness imports only functions with a class:
  the premises on the primitive calls hold at the precondition that the function is a declaration of
  the program, and those on the classified calls by `ModelClass.premise`.

Claim level (1): each result is a fact about every step of these externs, or about every
program that meets its premises.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open Lean

/-- A value that represents the number `a` of the domain `d` in the logical state `logical`
represents it in every related counted state `counted` in which its object is present: the
counted object has the payload of the logical one (`State.CountErasure`). -/
theorem NumberDomain.rep_counted (d : NumberDomain) {logical counted : CertiLean.Runtime.State}
    (h : Source.Ownership.Invariant.Rel logical counted) {a : Int} {value : SourceValue}
    (hrep : d.Rep logical a value)
    (hpresent : ∀ address, value = .heap address → (counted.heap address).isSome) :
    d.Rep counted a value := by
  have payload : ∀ {address object}, logical.heap address = some object →
      (counted.heap address).isSome →
        ∃ object', counted.heap address = some object' ∧ object'.payload = object.payload := by
    intro address object hlogical hcounted
    obtain ⟨object', hobject'⟩ := Option.isSome_iff_exists.mp hcounted
    obtain ⟨references, hghost⟩ := h.erasure.objects address object' hobject'
    rw [hlogical] at hghost
    cases hghost
    exact ⟨object', hobject', rfl⟩
  cases d with
  | nat =>
      obtain ⟨n, rfl, hsmall | ⟨hbound, address, object, rfl, hobject, hpayload⟩⟩ := hrep
      · exact ⟨n, rfl, .inl hsmall⟩
      · obtain ⟨object', hobject', hsame⟩ := payload hobject (hpresent address rfl)
        exact ⟨n, rfl, .inr ⟨hbound, address, object', rfl, hobject', hsame.trans hpayload⟩⟩
  | int =>
      rcases hrep with hsmall | ⟨hbig, address, object, rfl, hobject, hpayload⟩
      · exact .inl hsmall
      · obtain ⟨object', hobject', hsame⟩ := payload hobject (hpresent address rfl)
        exact .inr ⟨hbig, address, object', rfl, hobject', hsame.trans hpayload⟩

/-- The step of the comparison `c` on two values that represent the numbers `a` and `b` of its
domain: it keeps the state and returns the `Bool` of the comparison (the converse of
`NatComparison.prim_inv`). -/
theorem NatComparison.prim_of_rep (c : NatComparison) {state : CertiLean.Runtime.State}
    {a b : Int} {va vb : SourceValue} (ha : c.domain.Rep state a va)
    (hb : c.domain.Rep state b vb) :
    Source.Model.Prim c.source [va, vb] state state (Source.Model.boolVal (c.test a b)) := by
  cases c with
  | eq | lt | le =>
      obtain ⟨n, rfl, ha⟩ := ha
      obtain ⟨m, rfl, hb⟩ := hb
      first
        | (have hstep := Source.Model.Prim.natDecEq (s := state) ha hb
           rw [show decide (n = m) = test .eq n m by simp [test, Int.ofNat_inj]] at hstep
           exact hstep)
        | (have hstep := Source.Model.Prim.natDecLt (s := state) ha hb
           rw [show decide (n < m) = test .lt n m by simp [test, Int.ofNat_lt]] at hstep
           exact hstep)
        | (have hstep := Source.Model.Prim.natDecLe (s := state) ha hb
           rw [show decide (n ≤ m) = test .le n m by simp [test, Int.ofNat_le]] at hstep
           exact hstep)
  | intEq => exact Source.Model.Prim.intDecEq ha hb
  | intLt => exact Source.Model.Prim.intDecLt ha hb
  | intLe => exact Source.Model.Prim.intDecLe ha hb

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- A primitive step of an extern with a header row (`rowNames`) keeps the state and returns the
row call of its arguments: every other constructor names another function. -/
theorem Prim.row_inv {f : Name} (hrow : f ∈ rowNames) {vs : List Value} {s s' : State}
    {r : Value} (h : Prim f vs s s' r) : s' = s ∧ rowCall? f vs = some r := by
  cases h with
  | row call => exact ⟨rfl, call⟩
  | cAlias named ne _ =>
      exact absurd ((canonical_of_not_mem fun mem =>
        not_mem_rowNames_of_mem_externNames _ mem hrow).symm.trans named) ne
  | uintToNat named =>
      exact absurd hrow (narrowToNatNames_facts _ (ScalarKind.mem_narrowToNatNames named)).2.2
  | uintOfNat named =>
      exact absurd hrow (ofNatNames_facts _ (ScalarKind.ofNatName_mem named)).2.2.1
  | intOfInt named =>
      exact absurd hrow (ofIntNames_facts _ (ScalarKind.ofIntName_mem named)).2.2.1
  | uintOfBitVec named =>
      exact absurd hrow (ofBitVecNames_facts _ (ScalarKind.ofBitVecName_mem named)).2.2.1
  | intArith => exact absurd hrow (IntOp.facts ‹IntOp›).2.2.1
  | _ => exact absurd hrow (not_mem_rowNames_of_mem_externNames _ (by mem_by_index))

end CertiLean.Source.Model

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- A call whose steps under `primitives` keep the state, return no heap reference and are steps
from every state (`hsteps`) meets the premise of the class `persistent` and of the class
`tagged` under `primitives` on both sides. -/
theorem CallPremise.ofSteps {primitives : Primitives} {function : Name} {kind : CallClass}
    (hkind : kind = .persistent ∨ kind = .tagged)
    (hsteps : ∀ values logical logical' result,
      primitives.call function values logical logical' result →
        logical' = logical ∧ (∀ address, result ≠ .heap address) ∧
          ∀ counted, primitives.call function values counted counted result) :
    CallPremise primitives primitives function kind := by
  have hconcrete : ∀ values, ConcreteCall primitives primitives function values := by
    intro values logical logical' result hcall
    obtain ⟨hsame, hnot, hcounted⟩ := hsteps values logical logical' result hcall
    exact ⟨hsame, fun counted _ _ => ⟨fun address h => absurd h (hnot address), hcounted counted⟩⟩
  rcases hkind with rfl | rfl
  · exact fun values => ⟨hconcrete values, fun before after value hcall address h =>
      absurd h ((hsteps values before after value hcall).2.1 address)⟩
  · exact fun values => ⟨hconcrete values, fun logical logical' result hcall =>
      (hsteps values logical logical' result hcall).2.1⟩

/-- `ModelClass function kind`: the extern `function` of the source model (`Source.Model.Prim`)
belongs to a family of the class `kind`. -/
inductive ModelClass : Name → CallClass → Prop
  /-- The comparisons `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and
  `Int.decLe`, whose results are unboxed `Bool`s. -/
  | comparison (c : CompCert.V318.Concrete.Runtime.Contract.NatComparison) :
      ModelClass c.source .persistent
  /-- An extern with a header row, whose result is an unboxed scalar. -/
  | row {function : Name} (hrow : function ∈ rowNames) : ModelClass function .persistent
  /-- An `ofNat` conversion (`ScalarKind.ofNatName`), whose result is an unboxed word. -/
  | ofNat {kind : ScalarKind} {signed : Bool} {function : Name}
      (named : kind.ofNatName signed = function) : ModelClass function .persistent
  /-- An `ofInt` conversion (`ScalarKind.ofIntName`), whose result is an unboxed word. -/
  | ofInt {kind : ScalarKind} {function : Name} (named : kind.ofIntName = function) :
      ModelClass function .persistent
  /-- An `ofBitVec` conversion (`ScalarKind.ofBitVecName`), whose result is an unboxed word. -/
  | ofBitVec {kind : ScalarKind} {function : Name} (named : kind.ofBitVecName = function) :
      ModelClass function .persistent
  /-- `USize.toNat`, whose result is a tagged `Nat`. -/
  | usizeToNat : ModelClass ``USize.toNat .tagged
  /-- `UInt64.toNat`, whose result is a tagged `Nat`. -/
  | uint64ToNat : ModelClass ``UInt64.toNat .tagged
  /-- A narrow `toNat` conversion (`ScalarKind.narrowToNat?`), whose result is a tagged `Nat`. -/
  | narrowToNat {kind : ScalarKind} {function : Name} (named : kind.narrowToNat? = some function) :
      ModelClass function .tagged

/-- **Every extern of `ModelClass` meets the premise of its class** (`CallPremise`) under the
source model on both sides, at every list of argument values. A comparison reads the numbers of
its arguments, which a related counted state in which the objects of the arguments are present
holds with the same payloads (`NumberDomain.rep_counted`); the other externs read no object and
step from every state (`CallPremise.ofSteps`). -/
theorem ModelClass.premise {function : Name} {kind : CallClass} (h : ModelClass function kind) :
    CallPremise Source.Model.prims Source.Model.prims function kind := by
  cases h with
  | comparison c =>
      refine fun values => ⟨fun logical logical' result hcall => ?_, fun _ _ value hcall => ?_⟩
      · obtain ⟨va, vb, rfl⟩ :=
          CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_arguments hcall
        obtain ⟨a, b, ha, hb, rfl, rfl⟩ :=
          CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_inv hcall
        refine ⟨rfl, fun counted hrel hargs =>
          ⟨fun _ hheap => by simp [Source.Model.boolVal] at hheap, ?_⟩⟩
        exact c.prim_of_rep (c.domain.rep_counted hrel ha (hargs va (by simp)))
          (c.domain.rep_counted hrel hb (hargs vb (by simp)))
      · obtain ⟨va, vb, rfl⟩ :=
          CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_arguments hcall
        obtain ⟨a, b, -, -, -, rfl⟩ :=
          CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_inv hcall
        exact fun _ hheap => by simp [Source.Model.boolVal] at hheap
  | row hrow =>
      refine CallPremise.ofSteps (.inl rfl) fun values logical logical' result hcall => ?_
      obtain ⟨rfl, call⟩ := Source.Model.Prim.row_inv hrow hcall
      have hshape := Source.Model.rowCall?_eq_some call
      obtain ⟨_, _, _, -, -, -, hresult⟩ := hshape
      exact ⟨rfl, fun _ hheap => (nomatch hresult.symm.trans hheap),
        fun _ => Source.Model.Prim.row call⟩
  | ofNat named =>
      refine CallPremise.ofSteps (.inl rfl) fun values logical logical' result hcall => ?_
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfNat_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap), fun _ => Source.Model.Prim.uintOfNat named small⟩
  | ofInt named =>
      refine CallPremise.ofSteps (.inl rfl) fun values logical logical' result hcall => ?_
      obtain ⟨i, small, rfl, rfl, rfl⟩ := Source.Model.Prim.intOfInt_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap), fun _ => Source.Model.Prim.intOfInt named small⟩
  | ofBitVec named =>
      refine CallPremise.ofSteps (.inl rfl) fun values logical logical' result hcall => ?_
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfBitVec_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap),
        fun _ => Source.Model.Prim.uintOfBitVec named small⟩
  | usizeToNat =>
      refine CallPremise.ofSteps (.inr rfl) fun values logical logical' result hcall => ?_
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.usizeToNat_inv hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap), fun _ => Source.Model.Prim.usizeToNat small⟩
  | uint64ToNat =>
      refine CallPremise.ofSteps (.inr rfl) fun values logical logical' result hcall => ?_
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uint64ToNat_inv hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap), fun _ => Source.Model.Prim.uint64ToNat small⟩
  | narrowToNat named =>
      refine CallPremise.ofSteps (.inr rfl) fun values logical logical' result hcall => ?_
      obtain ⟨_, w, rfl, word, rfl, rfl⟩ := Source.Model.Prim.uintToNat_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap), fun _ => Source.Model.Prim.uintToNat named word⟩

/-- **Every step of an extern of `ModelClass` keeps the state and returns no heap reference**
under the source model, at every list of argument values: a comparison returns a `Bool`
(`NatComparison.prim_inv`), the other externs an unboxed scalar or a tagged value. -/
theorem ModelClass.step_inv {function : Name} {kind : CallClass} (h : ModelClass function kind)
    {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (hcall : Source.Model.Prim function values state state' result) :
    state' = state ∧ ∀ address, result ≠ .heap address := by
  cases h with
  | comparison c =>
      obtain ⟨va, vb, rfl⟩ :=
        CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_arguments hcall
      obtain ⟨a, b, -, -, hstate, rfl⟩ :=
        CompCert.V318.Concrete.Runtime.Contract.NatComparison.prim_inv hcall
      exact ⟨hstate, fun _ hheap => by simp [Source.Model.boolVal] at hheap⟩
  | row hrow =>
      obtain ⟨rfl, call⟩ := Source.Model.Prim.row_inv hrow hcall
      obtain ⟨_, _, _, -, -, -, hresult⟩ := Source.Model.rowCall?_eq_some call
      exact ⟨rfl, fun _ hheap => (nomatch hresult.symm.trans hheap)⟩
  | ofNat named =>
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfNat_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩
  | ofInt named =>
      obtain ⟨i, small, rfl, rfl, rfl⟩ := Source.Model.Prim.intOfInt_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩
  | ofBitVec named =>
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfBitVec_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩
  | usizeToNat =>
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.usizeToNat_inv hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩
  | uint64ToNat =>
      obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uint64ToNat_inv hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩
  | narrowToNat named =>
      obtain ⟨_, w, rfl, word, rfl, rfl⟩ := Source.Model.Prim.uintToNat_inv named hcall
      exact ⟨rfl, fun _ hheap => (nomatch hheap)⟩

/-- **A closed call of a function with a class keeps the state and returns no heap reference**
under the source model, when no declaration of `P` has a class and `ModelClass` admits every
class: no declaration has the name of the function, so the call is a step of the extern
(`Source.closedCall_cases`), and `ModelClass.step_inv`. So under the source model a `let` of a
call with a class binds no heap reference, also at a reference type. -/
theorem ModelClass.closedCall_inv {P : Source.Program} {calls : Name → Option CallClass}
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    {function : Name} {kind : CallClass} (hkind : calls function = some kind)
    {values : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (hcall : Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
      Source.Model.prims.call Source.Model.enter Source.Model.leave function values state state'
      result) :
    state' = state ∧ ∀ address, result ≠ .heap address := by
  rcases Source.closedCall_cases hcall with hprim | ⟨d, hd, rfl, -⟩
  · exact (hclass function kind hkind).step_inv hprim
  · simp [hcalls d hd] at hkind

/-- A function with borrow flags in the checker's `signature` (a declaration of `P` or a function
that the witness `W` imports) and without a class in `calls` is a declaration of `P`, with the
borrow flags of its parameters, when every function that `W` imports has a class. -/
theorem signature_decl {P : Source.Program} {W : Witness} {calls : Name → Option CallClass}
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none) {function : Name}
    {flags : List Bool}
    (hsign : signature { program := P, witness := W, entries := [] } function = some flags)
    (hnone : calls function = none) :
    ∃ d ∈ P.decls, d.name = function ∧ flags = d.params.toList.map (·.borrow) := by
  simp only [signature] at hsign
  split at hsign
  · rename_i decl hfind
    have hname := List.find?_some hfind
    exact ⟨decl, List.mem_of_find?_eq_some hfind, beq_iff_eq.mp hname,
      (Option.some.inj hsign).symm⟩
  · obtain ⟨before, after, heq, -⟩ := List.lookup_eq_some_iff.1 hsign
    exact absurd hnone
      (himports (function, flags) (heq ▸ List.mem_append_right before List.mem_cons_self))

/-- **`OwningCall.closedShaped` under the source model** on both sides (`Source.Model.prims`), for
every program `P` that the checker accepts with a witness `W` whose imported functions all have a
class in `calls` (`himports`), whose declarations are no primitives of the model (`hprims`), and
whose bodies `finalShape` accepts with classes that `ModelClass` admits: at every declaration of `P`
and every list of argument values, the closed calls meet `OwningCall` against the counted calls
closed over `P`, and the condition `Q`. The premises of `OwningCall.closedShaped` on the primitive
calls hold at the precondition that the function is a declaration of `P`, of which the source model
has no call (`Source.Model.Prim.not_of_not_mem`); `howned`, `hborrowed` and `hobject` reduce to
the declarations by `signature_decl`, and so does the precondition at the calls of the functions
with borrow flags and no class that a body makes (so each body run is the run under the calls `R'`
that `OwningCall.closedShaped` asks for, at `R' := R`), and `hclass` is `ModelClass.premise`. The
other premises are those of `OwningCall.closedShaped` at this precondition, from every caller
state (`inv := fun _ _ _ => True`). -/
theorem OwningCall.closedModel {P : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {Q : Source.CallRel (ghostRC (model Source.Model.prims))}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (howned : ∀ d ∈ P.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hobject : ∀ d ∈ P.decls, ∀ values state state' result,
      Q d.name values state state' result →
      if scalar d.name then ∀ address, result ≠ .heap address
      else result.IsObject ∧ ∀ payload, result = .tagged payload → tagged d.name = true)
    (hbody : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      (∀ function values state state' result, R function values state state' result →
        function ∈ P.names →
        OwningStep (closedCounted P.decls Source.Model.prims) function values
          (owned function values) (borrowed function values) state state' result ∧
          Q function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values state bound result final,
        CertiLean.bindParams (ghostRC (model Source.Model.prims)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model Source.Model.prims)) R) .empty bound body
          (.returned result final) →
        ∃ jumps : FVarId → List (Arg .impure) → Runtime.State → Prop,
          (∀ x ∈ pending d, ∃ value, bound.read x = some value ∧ value.IsObject ∧
            ∀ payload, value = .tagged payload →
              ((paramState d.params.toList).get? x).any (!·.definite)) ∧
          CasesFit (ghostRC (model { Source.Model.prims with call := R })) AltValue jumps bound
            body ∧
          (∀ param value, (param, value) ∈ d.params.toList.zip values →
            refType param.type = none → ∀ address, value ≠ .heap address) ∧
          Q d.name values state (Source.Model.leave state final) result)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value) :
    OwningCall { Source.Model.prims with
        call := Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave }
      (closedCounted P.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
        Source.Model.prims.call Source.Model.enter Source.Model.leave function values state state'
        result →
      Q function values state state' result := by
  have hprim : ∀ {function}, function ∈ P.names → ∀ {values state state' result},
      ¬ Source.Model.prims.call function values state state' result := fun hmem => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hmem
    exact Source.Model.Prim.not_of_not_mem (hprims d hd)
  refine (OwningCall.closedShaped (inv := fun _ _ _ => True) (fits := fun _ => []) (owned := owned)
    (borrowed := borrowed) (Q := Q) (pre := fun function _ => function ∈ P.names) hcheck hnodup
    hnames hshape htakes hlets hcalls
    (fun function kind hkind => (hclass function kind hkind).premise)
    (fun _ _ hpre _ _ _ hcall => absurd hcall (hprim hpre))
    (fun _ _ _ _ _ hpre hcall => absurd hcall (hprim hpre))
    (fun _ _ hsign hnone values => by
      obtain ⟨d, hd, rfl, rfl⟩ := signature_decl himports hsign hnone
      exact howned d hd values)
    (fun _ _ hsign hnone values => by
      obtain ⟨d, hd, rfl, rfl⟩ := signature_decl himports hsign hnone
      exact hborrowed d hd values)
    (fun _ _ hsign hnone => by
      obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
      exact hobject d hd)
    (fun R hsub hR d hd body hval values _ state bound result final _ hbind hexec => by
      obtain ⟨jumps, hvars, hfit, hheap, hQ⟩ :=
        hbody R hsub (fun _ _ _ _ _ h hf => hR _ _ _ _ _ h hf trivial) d hd body hval values
          state bound result final hbind hexec
      refine ⟨R, jumps, fun _ _ _ _ _ h => ⟨h, fun _ hsign hnone _ => ⟨?_, trivial⟩⟩, hexec, hvars,
        hfit, hheap, hQ⟩
      obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
      exact List.mem_map_of_mem hd)
    function values hfunction).imp (fun h _ _ _ hcall => h _ _ _ ⟨trivial, hcall⟩)
    fun h _ _ _ hcall => h _ _ _ trivial hcall

end CertiLean.Source.Ownership.Invariant
