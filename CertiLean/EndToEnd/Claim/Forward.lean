/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.EndToEnd.Claim.Constructor
import all CertiLean.EndToEnd.Claim.Focus
import all CertiLean.EndToEnd.Claim.Retained.Binding
public import CertiLean.EndToEnd.Claim.Packed
public import CertiLean.Simulation.Concrete.SelfTail.Let

/-! # Projections through helpers with erased arguments removed -/

@[expose] public section
namespace CertiLean.Source.Claim
open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

namespace Focus

/-- Mark just the argument whose image we observe. -/
def marks (pre post : List RootImage) :=
  List.replicate pre.length false ++ true :: List.replicate post.length false

private theorem marked {i : Image} (x : Focus i) (pre post : List RootImage) (s : State)
    (j : Nat) (flag : Bool) (found : (marks pre post)[j]? = some flag) :
    ∃ v, (ArgumentTree.layoutAll s (x.group pre post)).2[j]? = some v ∧
      (flag = true → Observes (ArgumentTree.layoutAll s (x.group pre post)).1 i x.path v) := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
  have len := ArgumentTree.layoutAll_length s (x.group pre post)
  have h : j < (ArgumentTree.layoutAll s (x.group pre post)).2.length := by
    rw [len]
    simpa only [marks, group, rootImages, List.length_append, List.length_replicate,
      List.length_cons, List.length_map] using lt
  let v := (ArgumentTree.layoutAll s (x.group pre post)).2[j]
  have hv : (ArgumentTree.layoutAll s (x.group pre post)).2[j]? = some v :=
    List.getElem?_eq_getElem h
  refine ⟨v, hv, ?_⟩
  rintro rfl
  have eq : j = pre.length := by
    by_cases earlier : j < pre.length
    · rw [marks, List.getElem?_append_left (by simpa using earlier)] at found
      simp [earlier] at found
    rw [marks, List.getElem?_append_right (by simpa using Nat.le_of_not_lt earlier),
      List.length_replicate] at found
    cases diff : j - pre.length with
    | zero => omega
    | succ k => simp [diff, List.getElem?_replicate] at found
  subst j
  obtain ⟨_, w, hw, see⟩ := x.group_read pre post s
  cases hv.symm.trans hw
  exact see _ ⟨Nat.le_refl _, fun _ _ => rfl⟩

end Focus
/-- The helper can read the selected input only via its actual caller slot. -/
def markedParameter (ps : List (Param .impure)) (passed : List Bool) (x : FVarId) : Bool :=
  decide ((parameterSlot x ps).bind (fun j => passed[j]?) = some true)

/-- A forwarding call binds the images of the selected arguments to the
helper's parameters. Its return image is observed back in the caller. -/
private theorem exec_forward {program : CompCert.V318.Concrete.CheckedProgram}
    {base : Primitives} {P : List (Decl .impure)} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {i : Image} {pre post : List RootImage}
    {B : Type} {encoding : Encoding B} {b : B} {d : LetDecl .impure}
    {helper : Decl .impure} {body : Code .impure} {xs : Array (Arg .impure)}
    {passed : List Bool}
    (focus : Focus i)
    (member : helper ∈ P) (callee : helper.value = .code body)
    (target : d.value = .fap helper.name xs)
    (arity : helper.params.toList.length = xs.toList.length)
    (sent : operandValues params (Focus.marks pre post) xs.toList = some passed)
    (computed : Focus.walk i (markedParameter helper.params.toList passed) focus.path body =
      some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (focus.group pre post) state args)
    (bound : bindParams (model (base.closeCalls P)) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model (base.closeCalls P)) .empty entry (.let d (.return d.fvarId))
        (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  let p := base.closeCalls P
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have relates := Focus.marked focus pre post
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)
  rw [laid] at relates
  obtain ⟨vs, eval, _, read⟩ := operands_read (s := Model.enter state)
    (p := p) (R := fun flag v => flag = true → Observes state i focus.path v)
    bound (cur := entry) (fun _ => rfl) relates sent
  obtain ⟨frame, bound'⟩ := CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq
    (rt := model p) (sourceState := Model.enter entry) (arity.trans eval.length_eq.symm)
  have preserved : frame.heap = entry.heap ∧ frame.next = entry.next :=
    State.heap_next_of_bindParams (state := Model.enter entry) bound'
  have heap : frame.heap = state.heap := preserved.1.trans (binding bound d.fvarId).1
  obtain ⟨result, last, run, decoded⟩ :=
    Focus.walk_exec (p := p) (state := entry) (entry := frame) (code := body)
      (encoding := encoding) (b := b)
      (live := markedParameter helper.params.toList passed) (i := i) (ks := focus.path)
      (by
        intro x hit
        simp only [markedParameter, decide_eq_true_eq] at hit
        obtain ⟨idx, slot, selected⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨_, localRead⟩ := binding bound' x
        rw [slot] at localRead
        obtain ⟨v, hv, seen⟩ := read idx true selected
        exact ⟨v, localRead.trans hv, (seen rfl).transport heap⟩) computed
  have step : EvalLet (model p) entry d.type d.value (Model.leave entry last) result := by
    rw [target]
    refine .fullApply eval ?_
    let rt := model (base.withPartialApply (GlobalInfo.ofDecls P))
    let c := closedCall (rt := rt) P base.call Model.enter Model.leave
    have lifted : bindParams (withCall rt c) helper.params.toList vs (Model.enter entry) =
        some frame := bound'
    exact closedCall_body (rt := model (base.withPartialApply (GlobalInfo.ofDecls P)))
      (prim := base.call) (enter := Model.enter) (leave := Model.leave) member callee
      ((bindParams_withCall c _ _ _).symm.trans lifted) run
  obtain ⟨n, seen⟩ := decoded
  refine ⟨result, (Model.leave entry last).write d.fvarId result,
    .letStep step (.return (Model.read_write_same ..)), n, ?_⟩
  rw [Image.read?_heap_eq (s := Model.leave entry last)
    (t := Model.leave state ((Model.leave entry last).write d.fvarId result)) rfl]
  exact seen

/-- The forwarded arguments are selected by slot, independently of which
source arguments Lean erased. Resolve the callee in the closed program. -/
def forwarded? (P : List (Decl .impure)) (params : List (Param .impure))
    {i : Image} (focus : Focus i) (pre post : List RootImage) : Code .impure → Option Image
  | .let d (.return x) => do
    let .fap f xs := d.value | none
    if x.name = d.fvarId.name then
      let helper ← P.find? (fun h => h.name == f)
      let .code body := helper.value | none
      if helper.params.toList.length = xs.toList.length then
        let passed ← operandValues params (Focus.marks pre post) xs.toList
        Focus.walk i (markedParameter helper.params.toList passed) focus.path body
      else none
    else none
  | _ => none

/-- Resolve a direct call against the actual declaration list of the runtime,
bind the selected arguments, then read back the returned projection. -/
private theorem exec_forwarded {program : CompCert.V318.Concrete.CheckedProgram}
    {base : Primitives} {P : List (Decl .impure)} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {i : Image} {pre post : List RootImage}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    (focus : Focus i)
    (computed : forwarded? P params focus pre post code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (focus.group pre post) state args)
    (bound : bindParams (model (base.closeCalls P)) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model (base.closeCalls P)) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  unfold forwarded? at computed
  split at computed <;> try contradiction
  rename_i d x
  split at computed <;> try contradiction
  rename_i f xs target
  split at computed <;> try contradiction
  rename_i same
  have eq : x = d.fvarId := congrArg FVarId.mk same
  subst x
  obtain ⟨helper, found, rest⟩ := Option.bind_eq_some_iff.mp computed
  have mem := List.mem_of_find?_eq_some found
  have test := List.find?_some found
  have name : helper.name = f := eq_of_beq test
  rw [← name] at target
  split at rest <;> try contradiction
  rename_i body callee
  split at rest <;> try contradiction
  rename_i arity
  obtain ⟨passed, sent, last⟩ := Option.bind_eq_some_iff.mp rest
  exact exec_forward focus mem callee target arity sent last layout bound

/-- One source run for the represented argument forest. The call case also
checks membership in the current closed environment. -/
inductive ImageProof : Primitives → List (Param .impure) → Forest → Code .impure → Image → Prop
  | construct {p ps images fit code value} (eq : constructed? ps images code = some value) :
      ImageProof p ps (.images images fit) code value
  | immediate {p : Primitives} {ps images fit code value}
      (literal : p.literal = LiteralEvaluation RuntimeLimits.lean64)
      (eq : constructorResult? true ps images code = some value) :
      ImageProof p ps (.images images fit) code value
  | project {p ps i} (x : Focus i) (pre post : List RootImage) {code value}
      (eq : Focus.walk i (fun y => parameterSlot y ps == some pre.length) x.path code = some value) :
      ImageProof p ps (x.forest pre post) code value
  | pack {p ps i} (x : Focus i) (pre post : List RootImage) {code value}
      (eq : Focus.pack i (fun y => parameterSlot y ps == some pre.length) x.path code = some value) :
      ImageProof p ps (x.forest pre post) code value
  | forward {base P ps i} (x : Focus i) (pre post : List RootImage) {code value}
      (eq : forwarded? P ps x pre post code = some value) :
      ImageProof (Primitives.closeCalls P base) ps (x.forest pre post) code value

/-- Build the terminating source execution from the checked body. -/
theorem ImageProof.exec {program : CompCert.V318.Concrete.CheckedProgram}
    {p : Primitives} {params : List (Param .impure)} {state entry : State} {args : List Value}
    {forest : Forest} {B : Type} {encoding : Encoding B} {b : B}
    {code : Code .impure} (proof : ImageProof p params forest code (encoding.image b))
    (layout : EndToEnd.InitialLayout program forest.trees state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model p) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  cases proof with
  | @construct _ _ images fit _ _ h =>
    obtain ⟨n, ok⟩ := Image.fits_all fit
    exact exec_constructed ok h layout bound
  | @immediate _ _ images fit _ _ literal h =>
    obtain ⟨n, ok⟩ := Image.fits_all fit
    exact exec_from (depth := n+1) (literals := true) (fun _ => literal) (by omega)
      (fun i hi => (ok i hi).mono (by omega)) h layout bound entry (fun _ => rfl) rfl (fun _ => rfl)
  | project x pre post h => exact x.exec pre post h layout bound
  | pack x pre post h => exact x.exec_pack pre post h layout bound
  | forward x pre post h => exact exec_forwarded x h layout bound

end CertiLean.Source.Claim
