/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.EnterJoin
import CertiLeanTest.Ownership.Call
import CertiLeanTest.Ownership.JoinTree

/-!
# An instance of the ownership contract of a callee with join points

* `outerJump_owningStep`: `OwningStep.ofReadyLifts` at a callee with the one owned parameter `p`
  and the body `jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, called with every value
  from every logical state: the body lift at every counted entry state is
  `outerJump_readyLifts`.
* `outer_closedReady`: `OwningCall.closedReady` at the program of that one declaration
  (`outerProgram`), which the checker accepts with the witness of the entries of `twoCtx`
  (`outer_check`, by `decide`): every closed call of the program, over the calls of `moveLogical`
  that return the one argument they own, meets `OwningCall` against the counted calls of
  `moveCounted` closed over the program, with the first argument owned and no borrowed one. The
  body lift is `outerJump_readyLifts` at the program, its witness and the checker's fuel.
* `callJump_readyLifts`, `callJump_liftedOwned`: `ReadyLifts.joinPoint` after
  `FinalTree.readyLifts` at `jp k (q) := return q; let s := g p; jmp k s`, an owning call before
  a jump (`FinalTree.owningCall` in a tree with jumps), over the calls of `moveLogical` that
  return the one argument they own, from `ownedP` on every two states with `Tracks`, `Backed`
  and present children, and its instance at `oneCell`: the counted run keeps the token of the
  returned value and grows its start state, without `ObjectsPresent`.
* `callJump_shape`: `FinalTree.ofShape` at `jumps = true`: the decidable shape check `finalShape`
  accepts the tree `let s := g p; jmp k s` of `callJump` with jumps.
* `callJump_joinShape`: `ReadyLifts.ofJoinShape` at `callJump`: the decidable check `joinShape`
  accepts it under the context of `retCtx` with `g` imported with one owned parameter, at the
  checker's fuel, so it lifts as in `callJump_readyLifts`, with every premise of the run met.
* `outer_flags`, `outerJump_run`: the signatures of `outerProgram` and the result of every
  returning run of `outerJump` (the value of `p`).
* `outer_closedJoinShaped`: `OwningCall.closedJoinShaped` at `outerProgram`: `joinShape` accepts
  its body (by `decide`), so every closed call of the program, over the calls of `moveLogical` at
  heap references, meets `OwningCall` and returns a heap reference.
* `outer_closedJoinTyped` and an `example` of it at one heap reference: the same contract by
  `OwningCall.closedJoinTyped`, with the pending reads and the scalar parameters from
  `ArgsTyped`.
* `joinCall_readyLifts`, `joinCall_liftedOwned`: `ReadyLifts.joinPoint` after
  `FinalTree.readyLifts` at `jp k (q) := let s := g q; return s; jmp k p`, an owning call in the
  body of a join point (`FinalTree.owningCall` in a body without jumps, signed by the checker's
  `signature`), with the same calls, states and instance at `oneCell`.
-/

namespace CertiLeanTest.Ownership.EnterJoin

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.Backed
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree

/-- `OwningStep.ofReadyLifts` at a callee with the one owned parameter `ownedParam` (`p`) and the
body `outerJump` (`jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, which the checker
accepts in check mode from `paramState [ownedParam]` under `twoCtx`, a context without join
points), called with every value `value` from every logical state, with the counted calls of
`moveCounted` (which return their one argument and change no state): `OwningStep` with the owned
argument `value` and no borrowed one. The body lift at every counted entry state is
`outerJump_readyLifts`. -/
theorem outerJump_owningStep (primitives : Primitives) (logical : Runtime.State)
    (value : Value) :
    OwningStep (moveCounted primitives) `outer [value] [value] [] logical
      (Model.leave logical (((Model.enter logical).write ownedParam.fvarId value).write
        (uniqFVarId 5) value)) value := by
  have hread : ((Model.enter logical).write ownedParam.fvarId value).read ownedParam.fvarId =
      some value := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model primitives)) .empty
      ((Model.enter logical).write ownedParam.fvarId value) outerJump
      (.returned value (((Model.enter logical).write ownedParam.fvarId value).write
        (uniqFVarId 5) value)) :=
    .joinPoint (.joinPoint (.jump (show (JoinEnv.empty.insert retJoin).insert retJoin₂
        (uniqFVarId 6) = some retJoin from rfl) (.cons (.fvar hread) .nil) rfl
      (.return (show (((Model.enter logical).write ownedParam.fvarId value).write
        (uniqFVarId 5) value).read (uniqFVarId 5) = some value by
          simp [State.read, State.write]))))
  refine OwningStep.ofReadyLifts (primitives := primitives) (params := [ownedParam])
    (body := outerJump) (fuel := 3) (ctx := twoCtx) (out := {})
    (fun _ _ htracks hbacked hchildren =>
      outerJump_readyLifts primitives _ twoCtx.program twoCtx.witness 1 htracks hbacked
        hchildren)
    rfl rfl rfl hexec (by simp) rfl ?_ ?_
  · intro param value hmem hnone
    cases hmem with
    | head => exact absurd hnone (by decide)
    | tail _ hmem => cases hmem
  · intro counted countedEntry countedFinal hbindC hrun
    obtain ⟨hheapE, hnextE⟩ := State.heap_next_of_bindParams hbindC
    obtain ⟨decl, _, bound, hdecl, -, hbindJ, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp
      ((Exec.joinPoint_iff _ _ _ _ _ _).mp ((Exec.joinPoint_iff _ _ _ _ _ _).mp hrun))
    obtain rfl : decl = retJoin := Option.some.inj (hdecl.symm.trans
      (show (JoinEnv.empty.insert retJoin).insert retJoin₂ (uniqFVarId 6) = some retJoin from rfl))
    obtain ⟨hheapJ, hnextJ⟩ := State.heap_next_of_bindParams hbindJ
    obtain ⟨_, -, hresult⟩ := (Exec.return_iff _ _ _ _ _).mp hbody
    injection hresult with _ hstate
    subst hstate
    refine And.intro ?_ rfl
    have hheap : countedFinal.heap = counted.heap := hheapJ.trans hheapE
    have hnext : countedFinal.next = counted.next := hnextJ.trans hnextE
    cases counted
    cases countedFinal
    simp only at hheap hnext
    subst hheap hnext
    rfl

/-- The declaration `outer p := jp k (q) := return q; jp k₂ (q) := return q; jmp k p`
(`outerJump`), with the one owned parameter `ownedParam` (`p`). -/
def outerDecl : Decl .impure where
  toSignature :=
    { name := `outer, levelParams := [], type := EndToEnd.obj, params := #[ownedParam] }
  value := .code outerJump
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `outerDecl`. -/
def outerProgram : Source.Program := { decls := [outerDecl], prims := [] }

/-- The witness that gives `outer` the join point entries of `twoCtx`. -/
def outerWitness : Witness := { joins := [(`outer, twoCtx.entries)] }

/-- The checker accepts `outerProgram` with `outerWitness`. -/
theorem outer_check : Ownership.check outerProgram outerWitness = true := by decide

/-- `OwningCall.closedReady` at `outerProgram`, which the checker accepts with `outerWitness`
(`outer_check`), over the calls of `moveLogical` that return the one argument they own, a value
that meets the condition `ok`, at the precondition `pre := fun _ _ => True`: every closed call of
the program meets `OwningCall` against the counted calls of `moveCounted` closed over the program,
with the first argument owned and no borrowed one. Each body run is its own lift: the body lift at
every counted entry state is `outerJump_readyLifts` at the program, its witness and the checker's
fuel `codeFuel outerJump + 1`. -/
theorem outer_closedReady (primitives : Primitives) (ok : Value → Prop) (function : Name)
    (values : List Value) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
          (moveLogical primitives ok).call Model.enter Model.leave }
      (closedCounted outerProgram.decls (moveCounted primitives)) function values (values.take 1)
      [] := by
  intro logical logical' result hcall
  refine (OwningCall.closedReady (inv := fun _ _ _ => True) (P := outerProgram) (W := outerWitness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (Q := fun _ _ _ _ _ => True) (pre := fun _ _ => True) outer_check
    (by simp [outerProgram, outerDecl]) ?_ (fun _ _ _ _ _ _ _ => trivial) ?_ ?_ function values
    trivial).1 logical logical' result ⟨trivial, hcall⟩
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro d hd values
    obtain rfl := List.mem_singleton.mp hd
    cases values <;> exact ⟨rfl, rfl⟩
  · intro R _ _ d hd body hval values _ state bound result final _ _ hexec
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    refine ⟨R, fun _ => [], [(uniqFVarId 5).name, (uniqFVarId 1).name], fun _ _ _ => True, hexec,
      fun _ _ htracks hbacked hchildren => outerJump_readyLifts _ _ outerProgram outerWitness 6
        htracks hbacked hchildren, fun param _ hmem hnone => ?_, trivial⟩
    have hparam := (List.of_mem_zip hmem).1
    simp only [outerDecl, List.mem_singleton] at hparam
    subst hparam
    exact absurd hnone (by decide)

/-- `jp k (q) := return q; let s := g p; jmp k s`: the owning call `g p` comes before the jump to
`k` with its result. -/
def callJump : Code .impure :=
  .jp retJoin (letCallObj (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 2)]))

/-- `ReadyLifts.joinPoint` for `k` after `FinalTree.readyLifts` of `let s := g p; jmp k s`
(`FinalTree.owningCall`, then `FinalTree.jump`), at `callJump` from `ownedP` with every frame on
every two states with `Tracks`, `Backed` and present children, over the calls of
`moveLogical primitives ok` (which return the one argument they own, here a heap reference)
against those of `moveCounted primitives`: under the empty join environment and the entry of
`retCtx` in a context of every program and witness that give `g` one owned parameter, with every
fuel from 1, every run of `callJump` that the checker accepts lifts to a counted run that keeps
the token of a returned value (`owned = true`) and grows the counted state (`grows = true`).
`ObjectsPresent` is not used. -/
theorem callJump_readyLifts (primitives : Primitives) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∃ address, value = .heap address) (program : Source.Program)
    (witness : Witness) (hsig : signature { retCtx with program, witness } `g = some [false])
    (fuel : Nat) {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Tracks primitives.byteOrder ownedP frame [] logical counted)
    (hbacked : Backed ownedP frame logical counted) (hchildren : ChildrenPresent counted) :
    ReadyLifts true (moveLogical primitives ok) (moveCounted primitives) (fun _ => [])
      [(uniqFVarId 5).name, (uniqFVarId 1).name] ownedP frame logical counted (fun _ _ _ => True)
      (fuel + 1) JoinEnv.empty { retCtx with program, witness } callJump true := by
  have howned : ∀ decl : FunDecl .impure, decl.value = .return (uniqFVarId 5) → true = true →
      LetsHold LetTyped decl.value ∧
      entryBackers ⟨decl.params.toList, ownedP.map (·.1), oneJoin.entry⟩ = true ∧
      (∀ (args : List (Arg .impure)) (logical : Runtime.State), True →
        ∀ values bound, EvalArgs (ghostRC (model (moveLogical primitives ok))) logical args
            values →
          CertiLean.bindParams (ghostRC (model (moveLogical primitives ok)))
            decl.params.toList values logical = some bound →
          ∃ jumps', CasesFit (ghostRC (model (moveLogical primitives ok))) AltValue jumps' bound
            decl.value) ∧
      (true = true → FieldSetsFresh [] decl.value) := fun decl hvalue _ => by
    rw [hvalue]
    exact ⟨by simp [LetsHold], rfl, fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => True, by simp [CasesFit]⟩,
      fun _ => .return⟩
  have hbase := FinalTree.readyLifts (owned := true) (grows := true)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (objects := fun _ => []) (signs := signature { retCtx with program, witness })
    (fuel := fuel) (frame := frame) (joins := JoinEnv.empty.insert retJoin)
    (ctx := { retCtx with program, witness, joins :=
      (uniqFVarId 6, ⟨#[joinParam].toList, [uniqFVarId 1], oneJoin.entry⟩) :: [] })
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := [])
    (code := letCallObj (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 2)]))
    (jumps := fun _ _ _ => True)
    (.owningCall (flags := [false]) rfl rfl rfl hsig
      (fun _ _ _ _ hvalues howned _ _ => by
        simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
          List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
        obtain ⟨value, harg, rfl⟩ := evalArgs_singleton hvalues
        obtain ⟨value', harg', rfl⟩ := evalArgs_singleton howned
        obtain rfl := Option.some.inj (harg'.fvar_read.symm.trans harg.fvar_read)
        exact move_owning primitives ok `g _ _ _)
      (fun _ _ _ _ _ _ hcall => by
        obtain ⟨-, -, hresult⟩ := hcall
        obtain ⟨_, rfl⟩ := hok _ hresult
        exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
      (by decide) (.jump rfl))
    (fun h => nomatch h) (fun _ _ h => h) (by simp [letCallObj, LetsHold, LetTyped])
    (fun _ _ _ => trivial) h (by simp [ownedP, uniqFVarId]) (by simp [ownedP]; rfl)
    (fun x hx => nomatch hx) (fun x hx => nomatch hx) (fun h => Bool.noConfusion h)
    hbacked hchildren fun _ => .let .jmp
  exact hbase.joinPoint (decl := retJoin) (entry := oneJoin.entry) (fuel := fuel)
    (signs := fun _ => none) (joins := JoinEnv.empty) (ctx := { retCtx with program, witness })
    (bodyNames := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (by simp [ownedP]) rfl rfl
    (by simp [retCtx, CertiLeanTest.Ownership.emptyCtx])
    (by simp [ownedP, joinParam, uniqFVarId]) (by simp) (.final (.return [] _) fun x hx => hx)
    (fun h => nomatch h) (fun _ _ h => nomatch h) (by simp [EntryOrigins, oneJoin])
    (by simp [oneJoin, uniqFVarId])
    (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx) (by simp [joinParam, uniqFVarId])
    (fun _ _ _ => ⟨fun _ _ _ _ x hx => (nomatch hx),
      fun _ _ hmem htype => (joinParam_object hmem htype).elim⟩) (howned retJoin rfl)

/-- `callJump_readyLifts` at `oneCell_tracks` and `ownedP_backed`, with the witness that gives `g`
one owned parameter: the checker accepts `callJump`, and its logical run, in which `g` returns the
token `.heap 0` of `p` as `s` and which jumps to `k` with `q := s` and returns `q`, lifts to a
counted run that returns `.heap 0` with the token of `q` (`LiftedOwned true`) and grows `oneCell`
(`GrowsTo`). -/
theorem callJump_liftedOwned (primitives : Primitives) :
    ∃ resultC, Exec (model (moveCounted primitives).withConcreteReferenceEffects) JoinEnv.empty
        oneCell callJump resultC ∧
      LiftedOwned (primitives := moveLogical primitives (∃ address, · = .heap address)) true []
        (.returned (.heap 0)
          ((oneCell.write (uniqFVarId 2) (.heap 0)).write (uniqFVarId 5) (.heap 0))) resultC ∧
      GrowsTo oneCell resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hreadS : (oneCell.write (uniqFVarId 2) (.heap 0)).read (uniqFVarId 2) = some (.heap 0) := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model (moveLogical primitives (∃ address, · = .heap address))))
      JoinEnv.empty oneCell callJump (.returned (.heap 0)
        ((oneCell.write (uniqFVarId 2) (.heap 0)).write (uniqFVarId 5) (.heap 0))) :=
    .joinPoint (.letStep (.fullApply (.cons (.fvar hread) .nil) ⟨rfl, rfl, 0, rfl⟩)
      (.jump (show JoinEnv.empty.insert retJoin (uniqFVarId 6) = some retJoin from rfl)
        (.cons (.fvar hreadS) .nil) rfl
        (.return (show ((oneCell.write (uniqFVarId 2) (.heap 0)).write (uniqFVarId 5)
          (.heap 0)).read (uniqFVarId 5) = some (.heap 0) by simp [State.read, State.write]))))
  obtain ⟨resultC, hrun, hlifted, hgrow⟩ := callJump_readyLifts primitives _ (fun _ h => h)
    retCtx.program { imports := [(`g, [false])] } (by with_unfolding_all rfl) 2 oneCell_tracks
    (ownedP_backed [] oneCell oneCell) oneCell_children
    ⟨rfl, fun _ => trivial, fun _ _ hjoin => (nomatch hjoin), fun _ _ _ hjoin => (nomatch hjoin)⟩
    _ _
    (by with_unfolding_all rfl) hexec
  exact ⟨resultC, hrun, hlifted, hgrow ⟨rfl, rfl⟩⟩

/-- `FinalTree.ofShape` at `jumps = true` for the tree `let s := g p; jmp k s` of `callJump`:
`finalShape` accepts it with `g` signed with one owned parameter and no class (by `decide`), so it
is a `FinalTree` with jumps (`FinalTree.owningCall`, then `FinalTree.jump`) for all primitive sets
whose calls of `g` meet `OwningCall` at their owned argument and return objects that are not
tagged, and its `let`s are typed (`finalShape_typed`). -/
theorem callJump_shape {primitives primitives' : Primitives}
    (hcall : ∀ (args : List (Arg .impure)) (state : Runtime.State)
      (values owned borrowed : List Value),
      EvalArgs (Runtime.model primitives) state args values →
      EvalArgs (Runtime.model primitives) state (callOwnedArgs [false] args) owned →
      EvalArgs (Runtime.model primitives) state (callOwnedArgs ([false].map (!·)) args)
        borrowed →
      OwningCall primitives primitives' `g values owned borrowed)
    (hresult : ∀ values state state' result, primitives.call `g values state state' result →
      result.IsObject ∧ ∀ payload, result ≠ .tagged payload) :
    FinalTree primitives primitives' (fun function => if function = `g then some [false] else none)
        (fun _ => []) true [(uniqFVarId 5).name, (uniqFVarId 1).name] []
        (letCallObj (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 2)])) ∧
      LetsHold LetTyped (letCallObj (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 2)])) := by
  have h : finalShape (fun function => if function = `g then some [false] else none)
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => none) true 2
      [(uniqFVarId 5).name, (uniqFVarId 1).name] [] []
      (letCallObj (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 2)])) = true := by
    decide
  refine ⟨FinalTree.ofShape (scalar := fun _ => false) (tagged := fun _ => false)
    (lets := fun _ => false) (calls := fun _ => none) (fun function flags hflags _ => ?_)
    (fun function flags hflags _ values state state' result _ hrun => ?_)
    (fun _ h => absurd h Bool.false_ne_true) (fun _ _ h => by simp at h) h,
    (finalShape_typed h).2⟩
  · by_cases hg : function = `g
    · subst hg
      simp at hflags
      subst hflags
      exact fun args state values owned borrowed hvalues howned hborrowed _ =>
        hcall args state values owned borrowed hvalues howned hborrowed state
    · simp [hg] at hflags
  · by_cases hg : function = `g
    · subst hg
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hresult _ _ _ _ hrun).1,
        fun payload h => absurd h ((hresult _ _ _ _ hrun).2 payload)⟩
    · simp [hg] at hflags

/-- `ReadyLifts.ofJoinShape` at `callJump` from `ownedP` with every frame on every two states with
`Tracks`, `Backed` and present children, over the calls of `moveLogical primitives ok` (which
return the one argument they own, here a heap reference) against those of
`moveCounted primitives`, under the context of `retCtx` with a witness that imports `g` with one
owned parameter: `joinShape` accepts `callJump` there with the checker's fuel (by `decide`), so
every run of `callJump` that the checker accepts lifts to a counted run that keeps the token of a
returned value (`owned = true`) and grows the counted state (`grows = true`). -/
theorem callJump_joinShape (primitives : Primitives) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∃ address, value = .heap address) {frame : List Runtime.Value}
    {logical counted : Runtime.State}
    (h : Tracks primitives.byteOrder ownedP frame [] logical counted)
    (hbacked : Backed ownedP frame logical counted) (hchildren : ChildrenPresent counted) :
    ReadyLifts true (moveLogical primitives ok) (moveCounted primitives) (fun _ => [])
      [(uniqFVarId 5).name, (uniqFVarId 1).name] ownedP frame logical counted (fun _ _ _ => True)
      (codeFuel callJump + 1) JoinEnv.empty
      { retCtx with witness := { imports := [(`g, [false])] } } callJump true := by
  have hshape : joinShape (fun function => if function = `g then some [false] else none)
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => none) (fun _ => [])
      [(uniqFVarId 5).name, (uniqFVarId 1).name] [] ownedP (codeFuel callJump + 1)
      { retCtx with witness := { imports := [(`g, [false])] } } callJump = true := by
    decide
  have hcall : ∀ (args : List (Arg .impure)) (state : Runtime.State)
      (values owned borrowed : List Value),
      EvalArgs (Runtime.model (moveLogical primitives ok)) state args values →
      EvalArgs (Runtime.model (moveLogical primitives ok)) state (callOwnedArgs [false] args)
        owned →
      OwningCall (moveLogical primitives ok) (moveCounted primitives) `g values owned
        borrowed := by
    intro args state values owned borrowed hvalues howned logical logical' result hstep
    have hvals : values = [result] := hstep.2.1
    subst hvals
    have hlen := hvalues.length_eq
    rcases args with _ | ⟨arg, _ | ⟨arg', rest⟩⟩
    · simp at hlen
    · simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
        List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
      obtain rfl := EvalArgs.values_eq hvalues howned
      exact move_owning primitives ok `g _ borrowed logical logical' _ hstep
    · exact absurd (Nat.succ.inj hlen) fun h => Nat.succ_ne_zero _ h.symm
  refine ReadyLifts.ofJoinShape (owned := true) (grows := true)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (signs := fun function => if function = `g then some [false] else none)
    (scalar := fun _ => false) (tagged := fun _ => false)
    (lets := fun _ => false) (calls := fun _ => none) (objects := fun _ => [])
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := []) (state := ownedP)
    (frame := frame) (logical := logical) (counted := counted) (jumps := fun _ _ _ => True)
    (fun function flags hflags _ args state values owned borrowed hvalues howned _ => ?_)
    (fun function flags hflags _ values state state' result hrun => ?_)
    (fun _ h => absurd h Bool.false_ne_true) (fun _ _ h => by simp at h) (fun h => nomatch h) h
    (by simp [ownedP]) (by simp [ownedP, uniqFVarId]) (by simp [ownedP]; rfl)
    (fun x hx => nomatch hx) (fun x hx => nomatch hx) (fun h => Bool.noConfusion h) hbacked
    hchildren hshape
    (fun function flags hflags => ?_) (fun decl hdecl _ _ _ _ _ => ?_) (fun _ _ _ => trivial)
  · by_cases hg : function = `g
    · subst hg
      simp at hflags
      subst hflags
      exact hcall args state values owned borrowed hvalues howned
    · simp [hg] at hflags
  · by_cases hg : function = `g
    · subst hg
      obtain ⟨-, -, hresult⟩ := hrun
      obtain ⟨_, rfl⟩ := hok _ hresult
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ h => nomatch h⟩
    · simp [hg] at hflags
  · by_cases hg : function = `g
    · subst hg
      simp at hflags
      subst hflags
      with_unfolding_all rfl
    · simp [hg] at hflags
  · obtain rfl := List.mem_singleton.mp hdecl
    exact ⟨fun _ _ _ _ => ⟨fun x hx => (nomatch hx),
        fun _ => ⟨fun _ _ _ => True, by show CasesFit _ _ _ _ (.return _); simp [CasesFit]⟩⟩,
      fun _ _ hmem htype => (joinParam_object hmem htype).elim⟩

/-- `let s : obj := g q`, binding the variable `s` that `uniqFVarId 2` names to a call of `g` on
the parameter `q` (`uniqFVarId 5`) of `oneJoin` at a reference type. -/
def callParam : LetDecl .impure :=
  { fvarId := uniqFVarId 2, binderName := `s, type := EndToEnd.obj,
    value := .fap `g #[.fvar (uniqFVarId 5)] }

/-- The join point `k (q) := let s := g q; return s`, whose body calls `g` on its parameter `q`. -/
def callJoin : FunDecl .impure :=
  .mk (uniqFVarId 6) `k #[joinParam] EndToEnd.obj (.let callParam (.return (uniqFVarId 2)))

/-- `jp k (q) := let s := g q; return s; jmp k p`: the owning call `g q` is in the body of the
join point. -/
def joinCall : Code .impure :=
  .jp callJoin (.jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)])

/-- `ReadyLifts.joinPoint` for `k` after `FinalTree.readyLifts` of `jmp k p`, at `joinCall`, whose
join point body `let s := g q; return s` is a `FinalTree` with a call under `OwningCall`
(`FinalTree.owningCall`, signed by the checker's `signature`), from `ownedP` with every frame on
every two states with `Tracks`, `Backed` and present children, over the calls of
`moveLogical primitives ok` (which return the one argument they own, here a heap reference)
against those of `moveCounted primitives`: under the empty join environment and the entry of
`retCtx` in a context of every program and witness that give `g` one owned parameter, with every
fuel from 1, every run of `joinCall` that the checker accepts lifts to a counted run that keeps
the token of a returned value (`owned = true`) and grows the counted state (`grows = true`).
`ObjectsPresent` is not used. -/
theorem joinCall_readyLifts (primitives : Primitives) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∃ address, value = .heap address) (program : Source.Program)
    (witness : Witness) (hsig : signature { retCtx with program, witness } `g = some [false])
    (fuel : Nat) {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Tracks primitives.byteOrder ownedP frame [] logical counted)
    (hbacked : Backed ownedP frame logical counted) (hchildren : ChildrenPresent counted) :
    ReadyLifts true (moveLogical primitives ok) (moveCounted primitives) (fun _ => [])
      [(uniqFVarId 5).name, (uniqFVarId 1).name] ownedP frame logical counted (fun _ _ _ => True)
      (fuel + 1) JoinEnv.empty { retCtx with program, witness } joinCall true := by
  have hparams : callJoin.params = #[joinParam] := rfl
  have hvalue : callJoin.value = .let callParam (.return (uniqFVarId 2)) := rfl
  have hbase := FinalTree.readyLifts (owned := true) (grows := true)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (objects := fun _ => []) (signs := fun _ => none) (fuel := fuel) (frame := frame)
    (joins := JoinEnv.empty.insert callJoin)
    (ctx := { retCtx with program, witness, joins :=
      (uniqFVarId 6, ⟨#[joinParam].toList, [uniqFVarId 1], oneJoin.entry⟩) :: [] })
    (names := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (vars := [])
    (code := .jmp (uniqFVarId 6) #[.fvar (uniqFVarId 1)]) (jumps := fun _ _ _ => True)
    (.jump rfl) (fun h => nomatch h) (fun _ _ h => nomatch h) (by simp [LetsHold])
    trivial h (by simp [ownedP, uniqFVarId]) (by simp [ownedP]; rfl)
    (fun x hx => nomatch hx) (fun x hx => nomatch hx) (fun h => Bool.noConfusion h)
    hbacked hchildren fun _ => .jmp
  exact hbase.joinPoint (decl := callJoin) (entry := oneJoin.entry) (fuel := fuel)
    (signs := signature { retCtx with program, witness }) (joins := JoinEnv.empty)
    (ctx := { retCtx with program, witness })
    (bodyNames := [(uniqFVarId 5).name, (uniqFVarId 1).name]) (by simp [ownedP]) rfl rfl
    (by simp [retCtx, CertiLeanTest.Ownership.emptyCtx])
    (by simp [ownedP, hparams, joinParam, uniqFVarId]) (by simp [hparams])
    (.owningCall (decl := callParam) (flags := [false]) rfl rfl rfl hsig
      (fun _ _ _ _ hvalues howned _ _ => by
        simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
          List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
        obtain ⟨value, harg, rfl⟩ := evalArgs_singleton hvalues
        obtain ⟨value', harg', rfl⟩ := evalArgs_singleton howned
        obtain rfl := Option.some.inj (harg'.fvar_read.symm.trans harg.fvar_read)
        exact move_owning primitives ok `g _ _ _)
      (fun _ _ _ _ _ _ hcall => by
        obtain ⟨-, -, hresult⟩ := hcall
        obtain ⟨_, rfl⟩ := hok _ hresult
        exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
      (by decide) (.final (.return [] _) fun x hx => nomatch hx))
    (fun h => nomatch h) (fun _ _ h => h) (by simp [EntryOrigins, oneJoin])
    (by simp [oneJoin, uniqFVarId])
    (by simp [oneJoin]; exact ⟨rfl, rfl⟩) (fun x hx => nomatch hx)
    (by simp [hparams, joinParam, uniqFVarId])
    (fun _ _ _ => ⟨fun _ _ _ _ x hx => (nomatch hx),
      fun _ _ hmem htype => (joinParam_object hmem htype).elim⟩)
    (fun _ => ⟨by simp [hvalue, callParam, LetsHold, LetTyped], rfl,
      fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => True, by simp [hvalue, CasesFit]⟩,
      fun _ => .let .return⟩)

/-- `joinCall_readyLifts` at `oneCell_tracks` and `ownedP_backed`, with the witness that gives `g`
one owned parameter: the checker accepts `joinCall`, and its logical run, which jumps to `k` with
`q := .heap 0`, in which `g` returns the token `.heap 0` of `q` as `s` and which returns `s`,
lifts to a counted run that returns `.heap 0` with the token of `s` (`LiftedOwned true`) and
grows `oneCell` (`GrowsTo`). -/
theorem joinCall_liftedOwned (primitives : Primitives) :
    ∃ resultC, Exec (model (moveCounted primitives).withConcreteReferenceEffects) JoinEnv.empty
        oneCell joinCall resultC ∧
      LiftedOwned (primitives := moveLogical primitives (∃ address, · = .heap address)) true []
        (.returned (.heap 0)
          ((oneCell.write (uniqFVarId 5) (.heap 0)).write (uniqFVarId 2) (.heap 0))) resultC ∧
      GrowsTo oneCell resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hreadQ : (oneCell.write (uniqFVarId 5) (.heap 0)).read (uniqFVarId 5) = some (.heap 0) := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model (moveLogical primitives (∃ address, · = .heap address))))
      JoinEnv.empty oneCell joinCall (.returned (.heap 0)
        ((oneCell.write (uniqFVarId 5) (.heap 0)).write (uniqFVarId 2) (.heap 0))) :=
    .joinPoint (.jump (show JoinEnv.empty.insert callJoin (uniqFVarId 6) = some callJoin from rfl)
      (.cons (.fvar hread) .nil) rfl
      (.letStep (.fullApply (.cons (.fvar hreadQ) .nil) ⟨rfl, rfl, 0, rfl⟩)
        (.return (show ((oneCell.write (uniqFVarId 5) (.heap 0)).write (uniqFVarId 2)
          (.heap 0)).read (uniqFVarId 2) = some (.heap 0) by simp [State.read, State.write]))))
  obtain ⟨resultC, hrun, hlifted, hgrow⟩ := joinCall_readyLifts primitives _ (fun _ h => h)
    retCtx.program { imports := [(`g, [false])] } (by with_unfolding_all rfl) 3 oneCell_tracks
    (ownedP_backed [] oneCell oneCell) oneCell_children
    ⟨rfl, fun _ => trivial, fun _ _ hjoin => (nomatch hjoin), fun _ _ _ hjoin => (nomatch hjoin)⟩
    _ _ (by with_unfolding_all rfl) hexec
  exact ⟨resultC, hrun, hlifted, hgrow ⟨rfl, rfl⟩⟩

/-- The checker's signatures at `outerProgram` with `outerWitness`: `outer` has one owned
parameter, and no other function is signed. -/
theorem outer_flags (function : Name) (flags : List Bool) (hsign : signature
    { program := outerProgram, witness := outerWitness, entries := [] } function = some flags) :
    flags = [false] := by
  cases h : outerDecl.name == function <;>
    simp only [signature, outerProgram, List.find?, h] at hsign
  · simp [outerWitness] at hsign
  · exact (Option.some.inj hsign).symm

/-- Every run of `outerJump` that returns, from the binding of the parameter of `outerDecl` to
`values` and under any calls `R`, returns the one value of `values`: it jumps to `k` with `p`,
whose body returns its parameter. -/
theorem outerJump_run {primitives : Primitives} {ok : Value → Prop}
    {R : CallRel (ghostRC (model (moveLogical primitives ok)))} {values : List Value}
    {state : Runtime.State} {bound : (ghostRC (model (moveLogical primitives ok))).State}
    {result : (withCall (ghostRC (model (moveLogical primitives ok))) R).Value}
    {final : (withCall (ghostRC (model (moveLogical primitives ok))) R).State}
    (hbind : CertiLean.bindParams (ghostRC (model (moveLogical primitives ok)))
      outerDecl.params.toList values (Model.enter state) = some bound)
    (hexec : Exec (withCall (ghostRC (model (moveLogical primitives ok))) R) .empty bound
      outerJump (.returned result final)) :
    values = [result] := by
    obtain ⟨decl, vs, after, hdecl, hargs, hbindJ, hjbody⟩ := (Exec.jump_iff _ _ _ _ _ _).mp
      ((Exec.joinPoint_iff _ _ _ _ _ _).mp ((Exec.joinPoint_iff _ _ _ _ _ _).mp hexec))
    obtain rfl : decl = retJoin := Option.some.inj (hdecl.symm.trans
      (show (JoinEnv.empty.insert retJoin).insert retJoin₂ (uniqFVarId 6) = some retJoin
        from rfl))
    obtain ⟨value, hread, hresult⟩ := (Exec.return_iff _ _ _ _ _).mp hjbody
    obtain ⟨v, hv, rfl⟩ := evalArgs_singleton hargs
    obtain ⟨param, hparam, rfl⟩ := bindParams_eq_some_singleton hbindJ
    obtain rfl : param = joinParam := (List.cons.inj hparam).1.symm
    have hq : (bound.write joinParam.fvarId v).read (uniqFVarId 5) = some v :=
      (State.read_write _ _ _ _).trans (ite_eq_left rfl)
    obtain rfl : v = value := Option.some.inj (hq.symm.trans hread)
    change CertiLean.bindParams _ [ownedParam] values _ = some bound at hbind
    rcases values with _ | ⟨w, _ | ⟨w', rest⟩⟩
    · simp [CertiLean.bindParams] at hbind
    · obtain ⟨param', hparam', rfl⟩ := bindParams_eq_some_singleton hbind
      obtain rfl : param' = ownedParam := (List.cons.inj hparam').1.symm
      have hp : ((Model.enter state).write ownedParam.fvarId w).read (uniqFVarId 1) =
          some w :=
        (State.read_write _ _ _ _).trans (ite_eq_left rfl)
      obtain rfl : w = v := Option.some.inj (hp.symm.trans hv.fvar_read)
      injection hresult with hres _
      subst hres
      rfl
    · simp [CertiLean.bindParams] at hbind

/-- `OwningCall.closedJoinShaped` at `outerProgram`, which the checker accepts with
`outerWitness` (`outer_check`), over the calls of `moveLogical` that return the one argument
they own, a value that meets `ok` (a heap reference), at the precondition that every argument is
a heap reference: every closed call of the program meets `OwningCall` against the counted calls of
`moveCounted` closed over the program, with the first argument owned and no borrowed one, and
returns a heap reference. `joinShape` accepts the body `outerJump` (by `decide`), which makes no
call, so its run is one under no calls (`exec_restrict`), and it returns the value of `p`. -/
theorem outer_closedJoinShaped (primitives : Primitives) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∃ address, value = .heap address) (function : Name)
    (values : List Value) (hvalues : ∀ value ∈ values, ∃ address, value = .heap address) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => True ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted outerProgram.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, True → closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        outerProgram.decls (moveLogical primitives ok).call Model.enter Model.leave function
        values state state' result →
      ∃ address, result = .heap address := by
  refine OwningCall.closedJoinShaped (inv := fun _ _ _ => True) (P := outerProgram)
    (W := outerWitness) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => false) (tagged := fun _ => false)
    (lets := fun _ => false) (calls := fun _ => none) (objects := fun _ _ => [])
    (pending := fun _ => []) (Q := fun _ _ _ _ result => ∃ address, result = .heap address)
    (pre := fun _ values => ∀ value ∈ values, ∃ address, value = .heap address) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ (fun _ _ _ _ _ _ hstep => hok _ hstep.2.2) ?_ ?_ ?_ ?_
    function values hvalues
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = ownedParam := by simpa [outerDecl] using hparam
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ _ ⟨_, hresult⟩
    subst hresult
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ h => nomatch h⟩
  · intro R _ _ d hd body hval values hpre state bound result final _ hbind hexec
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    have hres : ∃ address, result = .heap address := by
      obtain rfl := outerJump_run hbind hexec
      exact hpre _ (List.mem_singleton_self _)
    refine ⟨fun f vs s s' v => R f vs s s' v ∧ False, fun _ _ _ => True,
      fun _ _ _ _ _ h => h.2.elim,
      exec_restrict (S := fun _ => False) hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
        (by simp [LetsHold, FunLetsHold, outerJump, retJoin, retJoin₂]),
      fun _ h => (nomatch h), ?_, trivial, ?_, hres⟩
    · intro decl hdecl entry _ args before _
      have hdecl' : decl = retJoin ∨ decl = retJoin₂ := by
        simpa [joinDecls, outerJump] using hdecl
      have hvalue : decl.value = .return (uniqFVarId 5) := by
        rcases hdecl' with rfl | rfl <;> rfl
      have hparams : decl.params = #[joinParam] := by
        rcases hdecl' with rfl | rfl <;> rfl
      refine ⟨fun _ _ _ _ => ⟨fun x hx => (nomatch hx), fun _ _ _ => True, ?_⟩,
        fun _ _ hmem htype => (joinParam_object (by rw [hparams] at hmem; exact hmem) htype).elim⟩
      rw [hvalue]
      simp [CasesFit]
    · intro param _ hmem hnone
      have hparam := (List.of_mem_zip hmem).1
      simp only [outerDecl, List.mem_singleton] at hparam
      subst hparam
      exact absurd hnone (by decide)

/-- `OwningCall.closedJoinTyped` at `outerProgram` with `outerWitness`, over the calls of
`moveLogical` that return the one argument they own (a heap reference), at arguments that are
heap references and fit the parameter of `outer` (`ArgsTyped`): every closed call of the program
meets `OwningCall` against the counted calls of `moveCounted` closed over it and returns a heap
reference. Unlike `outer_closedJoinShaped`, the body run shows neither its pending reads nor that
the scalar parameters get no heap reference. -/
theorem outer_closedJoinTyped (primitives : Primitives) (ok : Value → Prop)
    (hok : ∀ value, ok value → ∃ address, value = .heap address) (function : Name)
    (values : List Value) (hvalues : ∀ value ∈ values, ∃ address, value = .heap address)
    (htyped : ∀ d ∈ outerProgram.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => True ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted outerProgram.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, True → closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        outerProgram.decls (moveLogical primitives ok).call Model.enter Model.leave function
        values state state' result →
      ∃ address, result = .heap address := by
  refine OwningCall.closedJoinTyped (inv := fun _ _ _ => True) (P := outerProgram)
    (W := outerWitness) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => false) (tagged := fun _ => false)
    (lets := fun _ => false) (calls := fun _ => none) (objects := fun _ _ => [])
    (pending := fun _ => []) (Q := fun _ _ _ _ result => ∃ address, result = .heap address)
    (pre := fun _ values => ∀ value ∈ values, ∃ address, value = .heap address) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ (fun _ _ _ _ _ _ hstep => hok _ hstep.2.2) ?_ ?_ ?_ ?_
    function values hvalues htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = ownedParam := by simpa [outerDecl] using hparam
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ _ ⟨_, hresult⟩
    subst hresult
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ h => nomatch h⟩
  · intro R _ _ d hd body hval values hpre _ state bound result final _ hbind hexec
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    obtain rfl := outerJump_run hbind hexec
    refine ⟨fun f vs s s' v => R f vs s s' v ∧ False, fun _ _ _ => True,
      fun _ _ _ _ _ h => h.2.elim,
      exec_restrict (S := fun _ => False) hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
        (by simp [LetsHold, FunLetsHold, outerJump, retJoin, retJoin₂]),
      ?_, trivial, hpre _ (List.mem_singleton_self _)⟩
    intro decl hdecl entry _ args before _
    have hdecl' : decl = retJoin ∨ decl = retJoin₂ := by
      simpa [joinDecls, outerJump] using hdecl
    have hvalue : decl.value = .return (uniqFVarId 5) := by
      rcases hdecl' with rfl | rfl <;> rfl
    have hparams : decl.params = #[joinParam] := by
      rcases hdecl' with rfl | rfl <;> rfl
    refine ⟨fun _ _ _ _ => ⟨fun x hx => (nomatch hx), fun _ _ _ => True, ?_⟩,
      fun _ _ hmem htype => (joinParam_object (by rw [hparams] at hmem; exact hmem) htype).elim⟩
    rw [hvalue]
    simp [CasesFit]

/-- The premises of `outer_closedJoinTyped` hold at the call of `outer` with one heap
reference. -/
example (primitives : Primitives) (address : Address) :
    OwningCall { moveLogical primitives fun value => ∃ address, value = .heap address with
        call := fun function values state state' result => True ∧
          closedCall (rt := ghostRC (model (moveLogical primitives fun value =>
              ∃ address, value = .heap address)))
            outerProgram.decls (moveLogical primitives fun value =>
              ∃ address, value = .heap address).call Model.enter Model.leave function values
            state state' result }
      (closedCounted outerProgram.decls (moveCounted primitives)) `outer [.heap address]
      [.heap address] [] :=
  (outer_closedJoinTyped primitives _ (fun _ h => h) `outer [.heap address]
    (fun _ h => ⟨address, List.mem_singleton.mp h⟩) fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ value = .heap address := by
        simpa [outerDecl] using hmem
      exact ⟨trivial, fun _ h => nomatch h⟩).1

end CertiLeanTest.Ownership.EnterJoin
