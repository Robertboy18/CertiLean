/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Report.Claim.Report
import CertiLean.Tactic.Certify.Report.ClosureRuns
import Init.ShareCommon

/-!
# A nonidentity sharing step and the real wrapper

A persistent map returns a representative at a different heap address.
The source step must allocate a fresh pair containing that object.
-/

namespace CertiLeanTest.Certify.Sharing

open Lean Lean.Elab Lean.Meta CertiLean CertiLean.EndToEnd
open CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Sharing
open CertiLean.Runtime (State HeapObject)

/-- A persistent constructor with no scalar area. -/
def node (fields : List SourceValue) (tag := 0) : HeapObject :=
  ⟨⟨.uncounted, tag, fields.length⟩, .constructor fields [] []⟩

/-- The input at 2 and the canonical object at 6 have identical fields.
The map method at 3 returns the Option at 4 pointing to 6. -/
def initial : CertiLean.Runtime.State where
  locals _ := none
  next := 7
  heap
    | 0 => some (node [.tagged 0, .heap 3, .heap 5, .heap 3, .heap 3])
    | 1 => some (node [.tagged 3, .tagged 4])
    | 2 | 6 => some (node [.tagged 7])
    | 3 => some ⟨⟨.uncounted, 245, 0⟩, .closure `find 2 []⟩
    | 4 => some (node [.heap 6] 1)
    | 5 => some ⟨⟨.uncounted, 245, 0⟩, .closure `insert 3 []⟩
    | _ => none

/-- A test method accepting just this lookup. -/
def calls : SourceCalls := fun name args s t v =>
  name = `find ∧ args = [.tagged 3, .heap 2] ∧ s = initial ∧ t = s ∧ v = .heap 4

/-- The unit increment fits the runtime's inline path. -/
theorem one : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
  rw [USize.le_iff_toNat_le, USize.toNat_one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
  decide

/-- Retaining an uncounted object leaves its heap unchanged. -/
theorem borrowed {s : CertiLean.Runtime.State} {a : Nat} {o : HeapObject}
    (read : s.heap a = some o) (refs : o.header.references = .uncounted) :
    SourceOp (MatchedApplyClosure calls) (.retain 1) [.heap a] s s (.tagged 0) := by
  apply SourceOp.retain one
  have h := CertiLean.Runtime.Increment.heap (count := (1 : USize).toNat) (check := true) read
  have same : s.replaceObject a (o.withReferences (o.header.references.increment 1)) = s := by
    have eq : o.withReferences (o.header.references.increment 1) = o := by
      rw [refs]
      change o.withReferences .uncounted = o
      rw [← refs]
      rfl
    rw [eq]
    have put : s.heap.insert a o = s.heap := by
      funext i
      by_cases same : i = a
      · subst i
        simp [CertiLean.Runtime.Heap.insert, read]
      · simp [CertiLean.Runtime.Heap.insert, same]
    unfold CertiLean.Runtime.State.replaceObject
    rw [put]
  rw [USize.toNat_one] at h ⊢
  rw [same] at h
  exact h

/-- The method is called through the shared closure application rule. -/
theorem found :
    MatchedApplyClosure calls (.heap 3) [.tagged 3, .heap 2] initial initial (.heap 4) := by
  refine .inr ⟨⟨3, ⟨⟨.uncounted, 245, 0⟩, .closure `find 2 []⟩, `find, [], initial, initial, rfl, rfl, nofun, rfl,
    by decide, by decide, .nil _, .tail (.uncounted rfl rfl) (.refl _ _),
    rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro a o eq h
  cases eq
  obtain rfl := Option.some.inj h
  rfl

/-- Execute a single instruction, letting the remaining trace determine
the final registers and heap. -/
theorem advance {i : Instruction} {rest r s t v}
    {post : Slots SourceValue → CertiLean.Runtime.State → Prop}
    (first : SourceOp (MatchedApplyClosure calls) i.op (i.args.map r) s t v)
    (last : ∃ out final, Run (SourceOp (MatchedApplyClosure calls)) rest
      (write r i.dst v) t out final ∧ post out final) :
    ∃ out final, Run (SourceOp (MatchedApplyClosure calls)) (i :: rest)
      r s out final ∧ post out final := by
  obtain ⟨out, final, run, done⟩ := last
  exact ⟨out, final, .step first run, done⟩

/-- The key is 2, the returned representative is 6 and the new state has
its own address, 7, distinct from the address 8 of the result pair. -/
theorem hit : ∃ s, Step (MatchedApplyClosure calls)
    [.tagged 0, .heap 0, .heap 1, .heap 2] initial s (.heap 8) ∧
    s.heap 8 = some ⟨⟨.singleThreaded 1, 0, 2⟩, .constructor [.heap 6, .heap 7] [] []⟩ := by
  have pair : Sharing.Code.pair.Fits := by
    simp only [Sharing.Code.pair, Source.Model.Answer.Fits, Source.Model.Answer.AllFit,
      Source.Model.Answer.boxed]
    decide
  let script := Sharing.Code.push 2 9 (.hit (.node 0 1 [])) ++ [Sharing.Code.inc 9, Sharing.Code.dec 2]
  let post (r : Slots SourceValue) (t : CertiLean.Runtime.State) :=
    ∃ s, SourceOp (MatchedApplyClosure calls) (.allocate Sharing.Code.pair)
      [r 9, r 13] t s (.heap 8) ∧
      s.heap 8 = some ⟨⟨.singleThreaded 1, 0, 2⟩, .constructor [.heap 6, .heap 7] [] []⟩
  suffices execution : ∃ r t, Run (SourceOp (MatchedApplyClosure calls))
      (Sharing.Code.body script) (start (.heap 0) (.heap 1) (.heap 2)) initial r t ∧ post r t by
    obtain ⟨r, t, body, s, allocated, lookup⟩ := execution
    exact ⟨s, ⟨_, _, _, _, rfl, script, r, t, .hit (.node 0 1 []), body, allocated⟩, lookup⟩
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.retain one (.taggedChecked _ _ _)) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.retain one (.taggedChecked _ _ _)) ?_
  refine advance (.release trivial (.tail (.uncounted rfl rfl) (.refl _ _))) ?_
  refine advance (.node (obj := node [.tagged 7]) rfl rfl (by decide) rfl rfl) ?_
  refine advance (borrowed rfl rfl) ?_
  refine advance (.retain one (.taggedChecked _ _ _)) ?_
  refine advance (borrowed rfl rfl) ?_
  refine advance (.applyFn rfl found) ?_
  refine advance (.field rfl rfl rfl) ?_
  refine advance (.release trivial (.tail (.uncounted rfl rfl) (.refl _ _))) ?_
  refine advance (borrowed rfl rfl) ?_
  refine advance (.release trivial (.tail (.uncounted rfl rfl) (.refl _ _))) ?_
  refine advance (.allocate pair ?_) ?_
  · intro i h
    change i ∈ [0, 1] at h
    simp at h
    rcases h with rfl | rfl <;> trivial
  refine ⟨_, _, .done, _, .allocate pair ?_, rfl⟩
  intro i h
  change i ∈ [0, 1] at h
  simp at h
  rcases h with rfl | rfl <;> trivial

/-- The closure branch bypasses the dictionary regardless of its code. -/
theorem skipClosure (apply : CheckedTable.Application) :
    SourceOp apply (.skip .closure) [.heap 3] initial initial (.heap 3) := by
  refine .skip (obj := ⟨⟨.uncounted, 245, 0⟩, .closure `find 2 []⟩) rfl ?_ trivial rfl
  rintro ⟨_, _, _, same⟩
  cases same

/-- Neither the reserved tag nor the array tag permits a direct bypass. -/
theorem excludedTags : ¬ Excluded .reserved ∧ ¬ Excluded .array := by
  exact ⟨id, id⟩

/-- A complete word is checked byte for byte, including zero bytes. -/
def bytes : List UInt8 := [0, 0, 15, 1, 2, 3, 254, 255]

/-- The final encoded scalar is part of the constructor guard. -/
theorem inspectBytes (apply : CheckedTable.Application) (s : CertiLean.Runtime.State)
    (stored : s.heap 0 = some ⟨⟨.uncounted, 1, 0⟩, .constructor [] [] bytes⟩) :
    SourceOp apply (.node 1 0 bytes) [.heap 0] s s (.heap 0) :=
  .node stored rfl (by decide) rfl rfl

/-- An unaligned span would leave some bytes of a copied machine word
unaccounted for, so it cannot be admitted by this rule. -/
theorem noPartialWord (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (x v : SourceValue) : ¬ SourceOp apply (.node 1 0 [7]) [x] s t v := by
  intro step
  generalize eq : Op.node 1 0 [7] = op at step
  cases step with
  | node _ _ _ _ aligned =>
    obtain ⟨_, _, rfl⟩ := Op.node.inj eq.symm
    contradiction
  | _ => contradiction

/-- An inner copy rechecks the actual parent, then allocates from the
saved child representatives and retains both, even when they alias. -/
theorem parentChecked : Sharing.Code.copyAt 19 (.node 2 bytes) 2 22 =
    [⟨.node 2 2 bytes, [19], 19⟩, ⟨.allocate (.node 2 [.argument 0, .argument 1] bytes),
      [22, 23], 14⟩, Sharing.Code.inc 22, Sharing.Code.inc 23] := rfl

/-- If a child callback changed a scalar byte, the previously recorded
span cannot justify the copy. -/
theorem staleParent (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (r out : Slots SourceValue) (parent : r 19 = .heap 0)
    (changed : s.heap 0 = some ⟨⟨.uncounted, 2, 2⟩,
      .constructor [.heap 1, .heap 2] [] [0, 0, 15, 1, 2, 3, 254, 0]⟩) :
    ¬ Run (SourceOp apply) (Sharing.Code.copyAt 19 (.node 2 bytes) 2 22) r s out t := by
  rw [parentChecked]
  intro run
  cases run with
  | step first =>
    change SourceOp apply (.node 2 2 bytes) [r 19] s _ _ at first
    rw [parent] at first
    generalize eq : Op.node 2 2 bytes = op at first
    cases first with
    | node lookup shape =>
      rw [changed] at lookup
      cases lookup
      cases shape
      exact (by decide : bytes ≠ [0, 0, 15, 1, 2, 3, 254, 0]) (Op.node.inj eq).2.2
    | _ => contradiction

/-- Exercise both ends of the USize range alongside a scalar field. -/
def words : List UInt64 := [0, 18446744073709551615]

/-- The parent has two object fields. Both are replaced by the same
representative, while the words and remaining bytes are copied. -/
theorem copyRecord (apply : CheckedTable.Application) (s : CertiLean.Runtime.State)
    (stored : s.heap 0 = some ⟨⟨.uncounted, 2, 2⟩,
      .constructor [.heap 1, .heap 2] words bytes⟩) :
    ExtendedOp apply (.record 2) [.heap 0] s s (.heap 0) ∧
      ExtendedOp apply (.construct 2 words bytes) [.heap 0, .heap 3, .heap 3] s
        (s.allocate ⟨⟨.singleThreaded 1, 2, 2⟩, .constructor [.heap 3, .heap 3] words bytes⟩).1
        (.heap s.next) := by
  refine ⟨.record stored rfl (by decide) rfl,
    .construct stored rfl rfl rfl rfl (by unfold CtorReady; decide) ?_⟩
  intro value member
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
  subst value
  trivial

/-- The copy must use the words actually stored after the lookups. -/
theorem staleWords (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (v : SourceValue)
    (stored : s.heap 0 = some ⟨⟨.uncounted, 2, 0⟩, .constructor [] [0, 0] bytes⟩) :
    ¬ ExtendedOp apply (.construct 2 words bytes) [.heap 0] s t v := by
  intro step
  generalize eq : Op.construct 2 words bytes = op at step
  cases step with
  | basic basic => subst op; cases basic
  | construct lookup shape =>
    rw [stored] at lookup
    cases lookup
    cases shape
    exact (by decide : words ≠ [0, 0]) (Op.construct.inj eq).2.1
  | _ => contradiction

/-- The parent register comes first. Aliased representatives are retained twice. -/
theorem recordSchedule : Sharing.Code.copyAt 20 (.record 2 words bytes) 2 21 =
    [⟨.construct 2 words bytes, [20, 21, 22], 14⟩, Sharing.Code.inc 21, Sharing.Code.inc 22] := rfl

/-- Constructor misses may recur below the root and reuse a cached child. -/
theorem recordWalk : ∃ code, Sharing.Code.Walk [2] 16 code := by
  exact ⟨_, .retry (container := .record 2 words bytes) (probes := [.miss (.record 0)]) rfl
    (by decide) (.saveNode (container := .record 3 words []) (probes := []) false rfl
      (.saveNode (container := .record 2 words bytes) (probes := [.hit (.record 0)]) true rfl
        .done))⟩

/-- A parent is retried only after the missing child has been saved.
The child inserts a fresh copy while the parent reuses a representative. -/
theorem traversal : ∃ code, Sharing.Code.Walk [2] 16 code := by
  exact ⟨_, .retry (container := .node 0 [])
    (probes := [.miss (.node 1 0 bytes)]) rfl (by decide)
    (.saveNode (container := .node 1 bytes) (probes := []) false rfl
      (.saveNode (container := .node 0 []) (probes := [.hit (.node 1 0 bytes)]) true rfl .done))⟩

/-- A two-element array visits both misses, last slot first. The second
scan retrieves the two stored representatives before inserting the parent. -/
theorem arrayTraversal : ∃ code, Sharing.Code.Walk [2] 16 code := by
  exact ⟨_, .retry (container := .array)
    (probes := [.miss (.special .mpz), .miss (.special .scalarArray)]) rfl (by decide)
    (.bytes bytes false (.number 7 true
      (.saveNode (container := .array)
        (probes := [.hit (.special .mpz), .hit (.special .scalarArray)]) false rfl .done)))⟩

/-- Even when both slots alias, retaining each slot is mandatory. -/
theorem arrayCopy : Sharing.Code.copy .array 2 18 =
    [⟨.allocate (.array 2 [.argument 0, .argument 1]), [18, 19], 14⟩,
      Sharing.Code.inc 18, Sharing.Code.inc 19] := rfl

/-- A heap integer is copied into a new heap object, even for a value
that could have been encoded as an immediate. -/
theorem copySmall (apply : CheckedTable.Application) (s : CertiLean.Runtime.State)
    (stored : s.heap 0 = some (Source.Model.intObject 7)) :
    SourceOp apply (.number 7) [.heap 0] s
      (s.allocate (Source.Model.intObject 7)).1 (.heap s.next) :=
  .number stored rfl

/-- Reading a byte array excludes larger scalar widths. -/
theorem widthChecked (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (v : SourceValue) (obj : HeapObject) (stored : s.heap 0 = some obj)
    (shape : obj.payload = .scalarArray 8 1 1 bytes) :
    ¬ SourceOp apply (.bytes bytes) [.heap 0] s t v := by
  intro step
  cases step with
  | bytes lookup data =>
    rw [stored] at lookup
    cases lookup
    rw [shape] at data
    cases data

/-- Strings may contain internal zero and multibyte characters. Only the
terminal zero is appended by the runtime encoding. -/
def sample : String := "a\x00β"

/-- The copy operation checks all five bytes and a character length of
three. The source string has spare capacity. -/
theorem copyString (apply : CheckedTable.Application) (s : CertiLean.Runtime.State)
    (stored : s.heap 0 = some ⟨⟨.uncounted, 249, 0⟩, .string 5 12 3 [97, 0, 206, 178, 0]⟩) :
    ExtendedOp apply (.text sample) [.heap 0] s s (.heap 0) ∧
      ExtendedOp apply (.allocate (.text sample)) [] s
        (s.allocate (HeapObject.initialString sample)).1 (.heap s.next) := by
  refine ⟨.text stored rfl, .basic (.allocate ?_ ?_)⟩
  · simp only [Source.Model.Answer.Fits, sample]
    decide
  · simp only [Source.Model.Answer.kept, List.not_mem_nil, false_implies, implies_true]

/-- A two-element array of four-byte values copies all eight bytes and
reduces its spare capacity without changing its width. -/
theorem copyWide (apply : CheckedTable.Application) (s : CertiLean.Runtime.State)
    (stored : s.heap 0 = some ⟨⟨.uncounted, 248, 4⟩, .scalarArray 4 2 9 bytes⟩) :
    ExtendedOp apply (.scalarArray 4 2 bytes) [.heap 0] s
      (s.allocate (scalarObject 4 2 bytes)).1 (.heap s.next) :=
  .scalarArray stored rfl (by decide) (by decide) (by decide) rfl (by decide)

/-- An array traversal can encounter both extra visit kinds. -/
theorem wideTraversal : ∃ code, Sharing.Code.Walk [2] 16 code := by
  exact ⟨_, .retry (container := .array)
    (probes := [.miss (.special .string), .miss (.special .scalarArray)]) rfl (by decide)
    (.scalarArray 4 2 bytes false (.text sample true
      (.saveNode (container := .array)
        (probes := [.hit (.special .string), .hit (.special .scalarArray)]) false rfl .done)))⟩

/-- The byte count must equal width times the logical size. -/
theorem rejectsPartialArray (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (v : SourceValue) : ¬ ExtendedOp apply (.scalarArray 8 2 bytes) [.heap 0] s t v := by
  intro step
  cases step with
  | basic basic => cases basic
  | scalarArray _ _ _ _ _ length _ => exact (by decide : bytes.length ≠ 8 * 2) length

/-- The ordinary callback contract cannot authorize an extra string copy. -/
theorem basicNoText (apply : CheckedTable.Application) (s t : CertiLean.Runtime.State)
    (v : SourceValue) : ¬ SourceOp apply (.text sample) [.heap 0] s t v := by
  intro step
  cases step

-- Check the real callback requirement. Reject added conditions, wrong
-- roots and fabricated contract lists.
run_cmd Command.liftTermElabM do
  let .ok proof ← (Imported.certifyRefinement ``ShareCommonT.withShareCommon).run
    | throwError "the sharing wrapper did not certify"
  let env ← getEnv
  let principal := proof.refines
  let extra := principal.getPrefix ++ `refines_sharing_graph
  unless (besideClaims principal.getPrefix principal principal #[principal, extra]).contains
      ("sharingGraph", extra) do
    throwError "the additional sharing claim is missing from the report"
  for (name, callback) in [(principal, SharingScope.callbacks), (extra, SharingScope.exactCallbacks)] do
    let type := (← getConstInfo name).type
    let some (premises, scope, _) := SharingScope.form? env type
      | throwError "unrecognized sharing claim"
    unless premises == #[callback] && scope.contains "lean_state_sharecommon" &&
        (unlistedBinders env name type).isEmpty && (← closureRuns? type).isSome do
      throwError "missing sharing callback requirement"
    let args := type.getAppArgs
    let wrong := mkConst ``True
    for altered in [← mkArrow wrong type, mkAppN type.getAppFn (args.set! 2 wrong),
        mkAppN type.getAppFn (args.set! 3 wrong)] do
      unless (SharingScope.form? env altered).isNone do
        throwError "accepted a changed sharing claim"

#assert_axioms ShareCommonT.withShareCommon.certified.refines
#assert_axioms ShareCommonT.withShareCommon.certified.refines_sharing_graph
#assert_axioms hit
#assert_axioms copyRecord
#assert_axioms staleWords
#assert_axioms recordSchedule
#assert_axioms recordWalk
#assert_axioms parentChecked
#assert_axioms staleParent
#assert_axioms copyString
#assert_axioms copyWide
#assert_axioms wideTraversal
#assert_axioms rejectsPartialArray
#assert_axioms basicNoText
#assert_axioms arrayTraversal
#assert_axioms copySmall
#assert_axioms widthChecked

end CertiLeanTest.Certify.Sharing
