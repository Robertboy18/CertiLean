/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.EndToEnd.Claim.Constructor
import all CertiLean.EndToEnd.Claim.Focus
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Packed
public import CertiLean.EndToEnd.Claim.Packed
public import CertiLean.EndToEnd.Claim.Retained.Traversal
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
    {source : Value} (atSlot : (ArgumentTree.layoutAll s (x.group pre post)).2[pre.length]? =
      some source)
    (j : Nat) (flag : Bool) (found : (marks pre post)[j]? = some flag) :
    ∃ v, (ArgumentTree.layoutAll s (x.group pre post)).2[j]? = some v ∧
      (flag = true → v = source) := by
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
  exact Option.some.inj (hv.symm.trans atSlot)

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
    (packed : Bool) (focus : Focus i)
    (member : helper ∈ P) (callee : helper.value = .code body)
    (target : d.value = .fap helper.name xs)
    (arity : helper.params.toList.length = xs.toList.length)
    (sent : operandValuesWith (some false) params (Focus.marks pre post) xs.toList = some passed)
    (computed : (if packed then Focus.pack else Focus.walk) i
      (markedParameter helper.params.toList passed) focus.path body = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (focus.group pre post) state args)
    (bound : bindParams (model (base.closeCalls P)) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model (base.closeCalls P)) .empty entry (.let d (.return d.fvarId))
        (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  let p := base.closeCalls P
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  let start := CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects
  obtain ⟨_, source, atSlot, observe⟩ := focus.group_read pre post start
  have relates := Focus.marked focus pre post start atSlot
  unfold start at relates observe
  rw [laid] at relates observe
  obtain ⟨vs, eval, _, read⟩ := operands_read (s := Model.enter state)
    (p := p) (R := fun flag v => flag = true → v = source)
    bound (cur := entry) (fun _ => rfl) relates (by simp) sent
  obtain ⟨frame, bound'⟩ := CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq
    (rt := model p) (sourceState := Model.enter entry) (arity.trans eval.length_eq.symm)
  have preserved : frame.heap = entry.heap ∧ frame.next = entry.next :=
    State.heap_next_of_bindParams (state := Model.enter entry) bound'
  have front : entry.heap = state.heap ∧ entry.next = state.next :=
    State.heap_next_of_bindParams (state := Model.enter state) bound
  have keep : Keeps state frame :=
    ⟨Nat.le_of_eq (preserved.2.trans front.2).symm, fun a _ => congrFun (preserved.1.trans front.1) a⟩
  let live := markedParameter helper.params.toList passed
  have reads : ∀ x, live x = true → frame.read x = some source := by
    intro x hit
    simp only [live, markedParameter, decide_eq_true_eq] at hit
    obtain ⟨idx, slot, selected⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, localRead⟩ := binding bound' x
    rw [slot] at localRead
    obtain ⟨v, hv, seen⟩ := read idx true selected
    exact (localRead.trans hv).trans (congrArg some (seen rfl))
  have executes : ∃ result last, Exec (model p) .empty frame body (.returned result last) ∧
      (Represent.image encoding).holds (Model.leave entry last) b result := by
    cases packed
    · exact Focus.walk_exec (live := live) (i := i) (ks := focus.path)
        (fun x h => ⟨source, reads x h, observe frame keep⟩) computed
    · exact Focus.pack_exec (live := live) (i := i) (ks := focus.path) reads
        (Focus.Stable.ready (fun t later => observe t (keep.trans later))) computed
  obtain ⟨result, last, run, decoded⟩ := executes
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
def forwardedWith? (packed : Bool) (P : List (Decl .impure)) (params : List (Param .impure))
    {i : Image} (focus : Focus i) (pre post : List RootImage) : Code .impure → Option Image
  | .let d (.return x) => do
    let .fap f xs := d.value | none
    if x.name = d.fvarId.name then
      let helper ← P.find? (fun h => h.name == f)
      let .code body := helper.value | none
      if helper.params.toList.length = xs.toList.length then
        let passed ← operandValuesWith (some false) params (Focus.marks pre post) xs.toList
        (if packed then Focus.pack else Focus.walk) i
          (markedParameter helper.params.toList passed) focus.path body
      else none
    else none
  | _ => none

/-- A helper that forwards the projection without constructing a new object. -/
def forwarded? := forwardedWith? false

/-- Resolve a direct call against the actual declaration list of the runtime,
bind the selected arguments, then read back the returned projection. -/
private theorem exec_forwarded {program : CompCert.V318.Concrete.CheckedProgram}
    {base : Primitives} {P : List (Decl .impure)} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {i : Image} {pre post : List RootImage}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    (packed : Bool) (focus : Focus i)
    (computed : forwardedWith? packed P params focus pre post code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (focus.group pre post) state args)
    (bound : bindParams (model (base.closeCalls P)) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model (base.closeCalls P)) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  unfold forwardedWith? at computed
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
  exact exec_forward packed focus mem callee target arity sent last layout bound

/-- One source run for the represented argument forest. The call case also
checks membership in the current closed environment. -/
inductive ImageProof : Primitives → List (Param .impure) → Forest → Code .impure → Image → Prop
  /-- A finite traversal checks all local operations, then either returns
  or discharges a verified tail call on the computed argument images. -/
  | traverse {p ps images fit code value fuel exit}
      (step : Traversal.stepWith? true fuel ps images code = some exit)
      (run : Traversal.ReturnsWith true p value exit) :
      ImageProof p ps (.images images fit) code value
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

  /-- The closed worker projects a field and allocates a single wrapper. -/
  | forwardPack {base P ps i} (x : Focus i) (pre post : List RootImage) {code value}
      (eq : forwardedWith? true P ps x pre post code = some value) :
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
  | @traverse _ _ images fit _ _ _ _ step run =>
    obtain ⟨_, ok⟩ := Image.fits_all fit
    exact Traversal.exec_stepWith ok step run layout bound
  | @construct _ _ images fit _ _ h =>
    obtain ⟨n, ok⟩ := Image.fits_all fit
    exact exec_constructed ok h layout bound
  | @immediate _ _ images fit _ _ literal h =>
    obtain ⟨n, ok⟩ := Image.fits_all fit
    exact exec_from (depth := n+1) (literals := true) (fun _ => literal) (by omega)
      (fun i hi => (ok i hi).mono (by omega)) h layout bound entry (fun _ => rfl) rfl (fun _ => rfl)
  | project x pre post h => exact x.exec pre post h layout bound
  | pack x pre post h => exact x.exec_pack pre post h layout bound
  | forward x pre post h => exact exec_forwarded false x h layout bound
  | forwardPack x pre post h => exact exec_forwarded true x h layout bound

end CertiLean.Source.Claim
