/- Released under Apache 2.0 license as described in the file LICENSE. -/
import CertiLean.Runtime.Contract.CountedDecrementReady
import CertiLean.Runtime.Contract.BranchDrops
import CertiLean.Tactic.Certify.ArrayTie
import CertiLean.Simulation.Concrete.Heap.OwnedFlowCheck
import CertiLean.Runtime.Contract.CoveredContract

/-! # Deriving ownership facts for read-only lets interleaved with drops -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- Selecting an arm only removes pending decrements. Membership alone
would lose multiplicities when two locals alias the same heap object. -/
private theorem armDrops :
    ∀ {alts : List (Alt .impure)} {alt : Alt .impure}, alt ∈ alts →
      (countedDecIds alt.getCode).Sublist (countedDecIdsList alts)
  | [], _, member => nomatch member
  | head :: tail, alt, member => by
    rcases List.mem_cons.mp member with rfl | rest
    · cases alt <;> exact List.sublist_append_left _ _
    · cases head <;> exact (armDrops rest).trans (List.sublist_append_right _ _)

/-- Select the original occurrence list or the budget shared across branches. -/
def readDropRoots (shared : Bool) (code : Code .impure) : List FVarId :=
  if shared then branchDrops code else countedDecIds code

/-- Ownership is needed only up to the last possible release. Subsequent
increments still go through the ordinary counted simulation, but no later
release needs the single-threaded heap invariant. -/
def readDropFactAt (shared : Bool) (code : Code .impure) :
    Option (CertiLean.Runtime.State → Prop) :=
  some fun state => match countedDecIds code with
    | [] => True
    | _ :: _ => CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared code) [] state
        false false true

/-- The conservative entry budget counts each occurrence in every arm. -/
abbrev readDropFact := readDropFactAt false

/-- Install the budget when a release is pending, forgetting it otherwise. -/
theorem readDropFactAt.of_ready {shared : Bool} {code : Code .impure} {s : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared code) [] s false false true) :
    InvariantHolds (readDropFactAt shared code) s := by
  simp only [readDropFactAt, InvariantHolds]
  split <;> first | trivial | exact ready

/-- A live continuation retains the entire selected budget. -/
private theorem pendingReady {shared : Bool} {code : Code .impure} {s : CertiLean.Runtime.State}
    (ready : InvariantHolds (readDropFactAt shared code) s) (pending : countedDecIds code ≠ []) :
    CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared code) [] s false false true := by
  simp only [readDropFactAt, InvariantHolds] at ready
  split at ready <;> first | contradiction | exact ready

/-- All the drop sites of a body of reads, terminal increments and
branches follow from the code itself. Before a release, reads must preserve the source
state and write a fresh destination. Read results may be heap pointers.
Both checked and unchecked drops can release strings and scalar arrays. -/
theorem CountedSites.of_readDropsAt (shared : Bool) {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {code : Code .impure}
    (keepDec : KeepsDecrement good) (keepRelease : KeepsRelease good)
    (terminal : ∀ {id n check next h}, CountedSuffix code (.inc id n check false next h) →
      countedDecIds next = [])
    (reads : ∀ {d : LetDecl .impure} {next}, CountedSuffix code (.let d next) →
      countedDecIds next ≠ [] →
      (∀ x ∈ countedDecIds next, x.name ≠ d.fvarId.name) ∧
      (∀ info args, d.value ≠ .ctor info args) ∧
      ∀ {s t v}, EvalLet (CertiLean.Runtime.model primitives) s d.type d.value t v → t = s) :
    CountedSites ids good primitives (fun _ _ _ => True) true false (readDropFactAt shared) code false true := by
  constructor
  · intro d next suffix
    -- After the last drop there is no ownership obligation, even for a
    -- constructor followed by stores. Stripping stores preserves the drop list.
    by_cases done : countedDecIds next = []
    · unfold CountedLetSite
      split <;> simp only [CountedLetCall, CountedLetStep, readDropFactAt,
        InvariantHolds, countedDecIds_strip, done] <;> exact by repeat' first | constructor | intro
    obtain ⟨fresh, nonctor, read⟩ := reads suffix done
    have step : CountedLetStep primitives (readDropFactAt shared (.let d next)) (readDropFactAt shared next) d := by
      intro s t v ready evaluation
      have ready := pendingReady ready done
      obtain rfl := read evaluation
      have protects : ∀ x ∈ readDropRoots shared next, x.name ≠ d.fvarId.name := by
        cases shared
        · exact fresh
        · exact fun x mem => fresh x ((branchDrops_sublist next).subset mem)
      have same : readDropRoots shared (.let d next) = readDropRoots shared next := by
        cases shared <;> rfl
      change CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared (.let d next)) [] _ false false true at ready
      rw [same] at ready
      apply readDropFactAt.of_ready
      exact ⟨ready.1.write protects, ready.2.1, ready.2.2.1, ready.2.2.2.1, fun _ mem => nomatch mem⟩
    unfold CountedLetSite
    split
    · rename_i eq
      exact (nonctor _ _ eq).elim
    all_goals first | exact step | exact ⟨step, by intros; trivial⟩
  · intro _ _ _ _ _ suffix
    intro s t v _ _ _
    simp only [readDropFactAt, InvariantHolds, terminal suffix]
  · intro _ _ _ _ _ _ _ holds
    cases shared <;> exact holds
  · intro ty result disc alts _ alt member s ready
    by_cases done : countedDecIds alt.getCode = []
    · simp only [readDropFactAt, InvariantHolds, done]
    have pending : countedDecIdsList alts ≠ [] := by
      intro empty
      have sub := armDrops member
      rw [empty] at sub
      exact done (List.eq_nil_of_sublist_nil sub)
    have ready := pendingReady ready pending
    apply readDropFactAt.of_ready
    cases shared
    · exact readySublist ready (armDrops member)
    · exact branchDropArms_ready member ready
  · intro _ id _ _ _ next _ _
    have step := CountedDropReady.of_ownedHead (projectionIds := ids) (id := id)
      (owned := readDropRoots shared next) (borrowed := []) (scalars := true) keepDec keepRelease
    obtain ⟨dec, rel, free, ready, after, closures⟩ := step
    cases shared <;> refine ⟨dec, rel, free, ready, ?_, closures⟩
    all_goals
      intro s t v check holds read step
      apply readDropFactAt.of_ready
      exact after holds read step

/-- The original occurrence budget is the unshared instance. -/
theorem CountedSites.of_readDrops {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {code : Code .impure}
    (keepDec : KeepsDecrement good) (keepRelease : KeepsRelease good)
    (noInc : ∀ {id n check next h}, CountedSuffix code (.inc id n check false next h) → False)
    (reads : ∀ {d : LetDecl .impure} {next}, CountedSuffix code (.let d next) →
      (∀ x ∈ countedDecIds next, x.name ≠ d.fvarId.name) ∧
      (∀ info args, d.value ≠ .ctor info args) ∧
      ∀ {s t v}, EvalLet (CertiLean.Runtime.model primitives) s d.type d.value t v → t = s) :
    CountedSites ids good primitives (fun _ _ _ => True) true false readDropFact code false true :=
  .of_readDropsAt false keepDec keepRelease (fun site => (noInc site).elim)
    (fun site _ => reads site)

/-- Test the additional ownership conditions on top of the counted body
check. The table selects calls whose source semantics preserve state. -/
def readDropCheck (reads : Name → Bool) : Nat → Code .impure → Bool
  | 0, _ => false
  | _ + 1, .return _ | _ + 1, .unreach _ => true
  | fuel + 1, .let d next =>
    let allowed := match d.value with
      | .fap name _ => reads name
      | .lit (.nat n) => decide (n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64)
      | .lit (.str _) => false
      | .lit _ => true
      | value => decide (ReadLet value)
    ((countedDecIds next).isEmpty ||
      (allowed && (countedDecIds next).all fun x => decide (x.name ≠ d.fvarId.name))) &&
      readDropCheck reads fuel next
  | fuel + 1, .inc _ _ _ persistent next =>
    (persistent || (countedDecIds next).isEmpty) && readDropCheck reads fuel next
  | fuel + 1, .dec _ count _ persistent objects next =>
    (count == 1 && !persistent && objects.isNone) && readDropCheck reads fuel next
  | fuel + 1, .sset _ _ _ _ _ next | fuel + 1, .uset _ _ _ next =>
    (countedDecIds next).isEmpty && readDropCheck reads fuel next
  | fuel + 1, .cases switch =>
    switch.alts.toList.all fun alt => readDropCheck reads fuel alt.getCode
  | _, _ => false

/-- Every reachable suffix is checked at the remaining recursion depth. -/
private theorem readDropCheck_suffix {reads : Name → Bool} {fuel : Nat} {code site : Code .impure}
    (checked : readDropCheck reads fuel code = true) (suffix : CountedSuffix code site) :
    ∃ depth, readDropCheck reads depth site = true := by
  induction suffix generalizing fuel with
  | refl => exact ⟨_, checked⟩
  | letNext _ ih | incNext _ ih | decNext _ ih | ssetNext _ ih | usetNext _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [readDropCheck, Bool.and_eq_true] at checked
      exact ih (fuel := fuel) checked.2
  | arm member _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [readDropCheck, List.all_eq_true] at checked
      exact ih (fuel := fuel) (checked _ member)

/-- Derive the per-site ownership proof from a successful check. No
function-specific proof is needed once the read table has been justified. -/
theorem CountedSites.of_readDropCheckAt (shared : Bool) {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {code : Code .impure}
    {reads : Name → Bool} {fuel : Nat}
    (keepDec : KeepsDecrement good) (keepRelease : KeepsRelease good)
    (literals : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (sound : ∀ name, reads name = true → ∀ args s t v, primitives.call name args s t v → t = s)
    (checked : readDropCheck reads fuel code = true) :
    CountedSites ids good primitives (fun _ _ _ => True) true false (readDropFactAt shared) code false true := by
  apply CountedSites.of_readDropsAt shared keepDec keepRelease
  · intro _ _ _ _ _ site
    obtain ⟨depth, ok⟩ := readDropCheck_suffix checked site
    cases depth with
    | zero => contradiction
    | succ => simpa [readDropCheck] using (Bool.and_eq_true_iff.mp ok).1
  intro d next site pending
  obtain ⟨depth, ok⟩ := readDropCheck_suffix checked site
  cases depth with
  | zero => contradiction
  | succ depth =>
    simp only [readDropCheck, Bool.and_eq_true] at ok
    obtain ⟨allowed, _⟩ := ok
    simp only [Bool.or_eq_true, List.isEmpty_iff, pending, false_or, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at allowed
    obtain ⟨allowed, fresh⟩ := allowed
    refine ⟨fresh, ?_, ?_⟩
    · intro info args eq
      rw [eq] at allowed
      contradiction
    · intro s t v eval
      generalize d.value = value at allowed eval
      split at allowed
      · cases eval with
        | fullApply _ call => exact sound _ allowed _ _ _ _ call
      · exact (naturalImmediateSourceResult literals (of_decide_eq_true allowed) eval).1
      · contradiction
      · have concrete := concreteLiteralEvaluation literals eval
        cases concrete <;> first | rfl | solve_by_elim
      · exact ReadLet.evalLet (of_decide_eq_true allowed) eval

/-- Recover the per-occurrence site facts from the same read check. -/
theorem CountedSites.of_readDropCheck {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {primitives : CertiLean.Runtime.Primitives} {code : Code .impure}
    {reads : Name → Bool} {fuel : Nat}
    (keepDec : KeepsDecrement good) (keepRelease : KeepsRelease good)
    (literals : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (sound : ∀ name, reads name = true → ∀ args s t v, primitives.call name args s t v → t = s)
    (checked : readDropCheck reads fuel code = true) :
    CountedSites ids good primitives (fun _ _ _ => True) true false readDropFact code false true :=
  .of_readDropCheckAt false keepDec keepRelease literals sound checked

open Source.Model

/-- These table operations neither allocate nor increment the result.
In particular, owned array lookups and thunk forcing are excluded. -/
abbrev readDropOp : ArrayOp → Bool := CertiLean.Tactic.Certify.ArrayCall.keptOp

/-- Each selected table row specifies equality of the two source states. -/
theorem readDropOp_sound {op : ArrayOp} (ok : readDropOp op = true)
    {args s t v} (step : op.Step args s t v) : t = s := by
  cases op <;> try contradiction
  all_goals
    simp only [ArrayOp.Step] at step
    repeat' first | assumption | obtain ⟨_, step⟩ := step

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Select read-only array and string operations first, then the scalar
header rows, comparisons and narrow conversions of the base model. -/
def readDropName (name : Name) : Bool :=
  match ArrayOp.all.find? (fun op => op.name == name) with
  | some op => readDropOp op
  | none => (CallResultType.contractNames ++ narrowToNatNames ++ Source.rowNames).contains
      (Source.canonical name)

/-- A selected call is a read in the source model with the array table.
The table's names are disjoint from base primitives, including aliases. -/
theorem readDropName_sound (name : Name) (ok : readDropName name = true) :
    ∀ args s t v, prims.withArrayCalls.call name args s t v → t = s := by
  intro args s t v call
  unfold readDropName at ok
  rw [CertiLean.EmitC.Utf8.Name.bytesBEq_eq] at ok
  split at ok
  · rename_i op found
    have hit := List.find?_some found
    have eq : op.name = name := eq_of_beq hit
    subst name
    exact readDropOp_sound ok ((call_withArrayCalls_prims op).mp call)
  · rename_i absent
    rcases call with base | ⟨op, rfl, _⟩
    · have mem := List.mem_of_elem_eq_true ok
      rcases List.mem_append.mp mem with cmp | row
      · exact (Prim.comparison_keeps cmp (Prim.toCanonical base)).1
      · exact ((Prim.toCanonical base).row_inv row).1
    · have miss := List.find?_eq_none.mp absent op (ArrayOp.mem_all op)
      exact (miss (by change (op.name == op.name) = true; simp)).elim

/-- Instantiate the site check with the source model's primitive calls and
array table. Only the two frame laws of the chosen memory relation remain. -/
theorem CountedSites.of_modelReads {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {code : Code .impure} {fuel : Nat}
    (keepDec : KeepsDecrement good) (keepRelease : KeepsRelease good)
    (checked : readDropCheck readDropName fuel code = true) :
    CountedSites ids good prims.withArrayCalls (fun _ _ _ => True) true false
      readDropFact code false true :=
  .of_readDropCheck keepDec keepRelease (fun _ _ _ _ step => step) readDropName_sound checked

end CertiLean.CompCert.V318.Concrete.Runtime
