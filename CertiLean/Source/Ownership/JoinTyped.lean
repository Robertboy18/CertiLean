/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.EnterJoin
public import CertiLean.Source.Ownership.TypedRun

/-!
# Typed calls of bodies with join points

`OwningCall.closedJoinTyped` (`Ownership/EnterJoin.lean`) asks of every body run the calls it
makes, the run under them, the jump facts of its join points and that it fits the `cases` of the
tree after them. The decidable check `checkedCalls` (`Ownership/TypedRun.lean`) gives the calls
and the run, as `bodies_fields` does for `OwningCall.closedTyped`, for every program:

* `OwningCall.closedJoinFields`: the closed calls of a program that the checker accepts, whose
  bodies pass `joinShape` and `checkedCalls`, meet `OwningCall` from the caller states at which
  the function and the values meet a condition `inv` that implies `FieldsObjects`, at values that
  fit the parameters, and return values of the kinds of their functions (`KindResults`), when the
  body runs meet the jump facts and fit the `cases` of the tree after the join points and every
  body run is a run under calls that meet `inv` from the states of `FieldsObjects`; at
  `inv := fun _ _ => FieldsObjects` every run is one (`Source.exec_mono`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `OwningCall.closedJoinTyped` at a condition `inv` of the function, the values and the caller
state that implies `FieldsObjects` (`hinv`) and the result condition `KindResults`: for every
program `P` that the checker accepts with `W`, whose bodies pass `joinShape` (as in
`OwningCall.closedJoinShaped`) and `checkedCalls` (as in `bodies_fields`), under primitives that
keep the locals, the kinds and `FieldsObjects` and calls that return values of the kinds
`callKinds`, every closed call from a caller state of `inv` at values that meet `pre` and fit the
parameters meets `OwningCall` against the counted calls closed over the program and returns a
value of the kind of its function, when the body runs under every call relation below the closed
calls meet the jump facts (`hjumps`) and fit the `cases` of the tree after the join points from
caller states of `inv` (`hcases`), and every such body run is a run under calls that meet `inv`
from the states of `FieldsObjects` (`hrestrict`; at `inv := fun _ _ => FieldsObjects` it is
`Source.exec_mono`). The body premise is as in `bodies_fields`: `closedCall_typed` gives the kinds
and `FieldsObjects` of the calls, `exec_fieldsRestrict` the run under calls at typed values from
states of `FieldsObjects` (after `hrestrict`), `exec_fieldsObjects` its result. -/
theorem OwningCall.closedJoinFields {primitives primitives' : Primitives}
    {pre : Name → List Runtime.Value → Prop} {P : Source.Program} {W : Witness}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hparamNames : ∀ d ∈ P.decls, ∀ param ∈ d.params.toList, param.fvarId.name ∈ names d)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      joinShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        (objects d) (names d) (pending d)
        (paramState d.params.toList) (codeFuel body + 1)
        { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] } body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps bound
        (joinTail body))
    (hjumps : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      ∀ decl ∈ joinDecls body, ∀ entry,
        ((W.joins.lookup d.name).getD []).lookup decl.fvarId = some entry →
        ∀ args before, jumps decl.fvarId args before →
          (∀ values' after,
            EvalArgs (ghostRC (model { primitives with call := R })) before args values' →
            CertiLean.bindParams (ghostRC (model { primitives with call := R }))
              decl.params.toList values' before = some after →
            (∀ x ∈ objects d
                ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
              ∃ address, after.read x = some (.heap address)) ∧
            ∃ jumps', CasesFit (ghostRC (model { primitives with call := R })) AltValue
              jumps' after decl.value) ∧
          ∀ param arg, (param, arg) ∈ decl.params.toList.zip args →
            refType param.type = none → ∀ value,
              EvalArg (ghostRC (model { primitives with call := R })) before arg value →
              ∀ address, value ≠ .heap address)
    (hinv : ∀ function values state, inv function values state → FieldsObjects state)
    (hrestrict : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        Exec (Source.withCall (ghostRC (model primitives))
            fun function values state state' result => R function values state state' result ∧
              (FieldsObjects state → inv function values state)) .empty bound body
          (.returned result final))
    (function : Name) (values : List Runtime.Value) (hvalues : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result := by
  refine OwningCall.closedJoinTyped hcheck hnodup hnames hparamNames hshape htakes hlets hcalls
    hclass hprim hprimQ howned hborrowed KindResults.object ?_ function values hvalues htyped
  intro R hsub _ d hd body hval values _ hargs state bound result final hstate hbind hexec
  have hrun := hrestrict R hsub d hd body hval values hargs state bound result final hstate hbind
    hexec
  have hcallTyped : ∀ f vs (s s' : Runtime.State) v,
      (R f vs s s' v ∧ (FieldsObjects s → inv f vs s)) → ArgsFit P.decls f vs →
      FieldsObjects s → FieldsObjects s' ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v :=
    fun _ _ _ _ _ h hf => closedCall_typed hkeeps hprims hfields hnames hcall hchecked
      (hsub _ _ _ _ _ h.1) hf
  have hlocals : ∀ f vs (s s' : Runtime.State) v,
      (R f vs s s' v ∧ (FieldsObjects s → inv f vs s)) → s'.locals = s.locals :=
    fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h.1)
  have hkinds : ∀ f kind, callKinds { program := P, witness := W, entries := [] } calls scalar
      tagged f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
      (v : Runtime.Value), (R f vs s s' v ∧ (FieldsObjects s → inv f vs s)) →
      ArgsFit P.decls f vs → FieldsObjects s → ValueFits kind v :=
    fun _ kind hkind _ _ _ _ h hf hs => (hcallTyped _ _ _ _ _ h hf hs).2 kind hkind
  have hheap : ∀ f vs (s s' : Runtime.State) v,
      (R f vs s s' v ∧ (FieldsObjects s → inv f vs s)) → ArgsFit P.decls f vs →
      FieldsObjects s → FieldsObjects s' :=
    fun _ _ _ _ _ h hf hs => (hcallTyped _ _ _ _ _ h hf hs).1
  have hvars := hargs.vars (hnames d hd) hbind
  obtain ⟨_, _, hbody⟩ := hchecked d hd body hval
  have hentry : FieldsObjects bound :=
    ((hinv _ _ _ hstate).ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind
  refine ⟨fun f vs s s' v => (R f vs s s' v ∧ (FieldsObjects s → inv f vs s)) ∧
      ArgsFit P.decls f vs ∧ FieldsObjects s, jumps,
    fun f vs s s' v h => ⟨h.1.1, fun flags hsign hnone =>
        ⟨hpre f flags hsign hnone vs h.2.1, h.2.1, h.1.2 h.2.2⟩⟩,
    exec_fieldsRestrict hkeeps hprims hfields hlocals hkinds hheap hrun
      (fun _ _ h => by simp [JoinEnv.empty] at h) hvars hentry hbody,
    hjumps _ (fun _ _ _ _ _ h => hsub _ _ _ _ _ h.1.1) d hd body hval,
    CasesFit.restrict (fun _ _ _ _ _ h => h.1.1) (joinTail body) (fun _ _ _ h => h)
      (hcases R hsub d hd body hval values hargs state bound hstate hbind), ?_⟩
  exact (exec_fieldsObjects hkeeps hprims hfields hlocals hkinds hheap hrun
    (fun _ _ h => by simp [JoinEnv.empty] at h) hvars hentry hbody).2

end CertiLean.Source.Ownership.Invariant
