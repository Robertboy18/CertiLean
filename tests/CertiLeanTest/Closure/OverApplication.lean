/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Contract.Route.Parts
import CertiLean.Contract.Route.DirectApplications
import CertiLean.Simulation.Concrete.Closure.ReturnedPointer
import CertiLeanTest.Header.ApplicationTotal
import CertiLean.Tactic.Axioms

/-! # Calling an identity closure on another closure and one more argument

The first identity returns its closure-valued argument. The remaining
argument is supplied to this returned closure. The order of calls and
both frees are checked against the counted runtime layer.
-/

namespace CertiLeanTest.Closure.OverApplication

open Lean CertiLean.Runtime

def start :=
  let inner := (State.empty.allocateClosure `identity 1 []).1
  (inner.allocateClosure `identity 1 []).1

def finish := (start.eraseObject 1).eraseObject 0

def identity (f : Name) (args : List Value) (s t : State) (v : Value) : Prop :=
  f = `identity ∧ t = s ∧ args = [v] ∧ v.IsObject

theorem source : overApplyClosure identity
    (CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure identity)
    (.heap 1) [.heap 0, .tagged 13] start finish (.tagged 13) := by
  let fn := HeapObject.initialClosure `identity 1 []
  exact ⟨1, fn, `identity, [], [.heap 0], [.tagged 13], start, start, start.eraseObject 1,
    .heap 0, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    .exclusive rfl rfl, ⟨rfl, rfl, rfl, trivial⟩,
    .inl ⟨0, fn, `identity, [], rfl, rfl, rfl, rfl, by decide, by decide,
      ⟨rfl, rfl, rfl, trivial⟩⟩⟩

/-- The shared branch retains the existing reference throughout the
first call. The closing decrement is nonfinal. -/
theorem sharedSource :
    let old := HeapObject.initialClosure `identity 1 []
    let shared := old.withReferences (.singleThreaded 2)
    let before := start.replaceObject 1 shared
    let released := before.replaceObject 1 old
    overApplyClosure identity
      (CertiLean.CompCert.V318.Concrete.Runtime.MatchedApplyClosure identity)
      (.heap 1) [.heap 0, .tagged 13] before (released.eraseObject 0) (.tagged 13) := by
  intro old shared before released
  have lookup : before.heap 1 = some shared := rfl
  exact ⟨1, shared, `identity, [], [.heap 0], [.tagged 13], before, before, released, .heap 0,
    rfl, lookup, rfl, rfl, by decide, by decide, by decide, by decide,
    .shared (by nofun) (.nil _) lookup rfl (by nofun)
      (ReferenceDecrement.nonfinal (references := .singleThreaded 1) lookup rfl),
    ⟨rfl, rfl, rfl, trivial⟩, .inl ⟨0, old, `identity, [], rfl, rfl, rfl, rfl,
      by decide, by decide, ⟨rfl, rfl, rfl, trivial⟩⟩⟩

theorem rejectsSaturation {call t v} :
    ¬ saturatingApplyClosure call (.heap 1) [.heap 0, .tagged 13] start t v := by
  intro h
  have bad := (h.arity (old := HeapObject.initialClosure `identity 1 []) rfl rfl).1
  contradiction

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Runtime.Header.Inline ClosureApplicationRuntimeLayer
open CertiLeanTest.Header.ApplicationTotal CertiLeanTest.Header.ExternalCall

private def code (_ : Name) : Concrete.Value := .pointer (.bit1 .one) Offset.zero

private theorem computes (p : CheckedProgram)
    {a : BlockAllocation} {x : SourceValue} {v : Concrete.Value}
    (arg : a.ValueRelation x v) (object : x.IsObject) :
    Computes p Interface.empty identityFunction [v] v := by
  obtain ⟨rep, _⟩ := arg
  cases rep <;> try contradiction
  all_goals
    refine computes_of_callsReturn_reader
      (var := declaredParameterValue? identityFunction.parameters [_]) (by decide)
      (fun _ h => by cases List.mem_singleton.mp h; exact .pointer _ _) rfl
      ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? (fun _ => .tail (fun _ => rfl))

private theorem identityRuns {p : CheckedProgram} {codes : Name → Concrete.Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (ids : ProjectionHeaderClight.Identifiers)
    (found : (clightModel p Interface.empty).findFunction (codes `identity) =
      some (.internal identityFunction))
    (kept : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CalleesRunWith p Interface.empty ids codes identity extra := by
  refine CalleesRunWith.of_computesAtEntry (fun _ _ _ _ _ _ _ => rfl) ?_ kept
  rintro f args s t x ⟨rfl, rfl, rfl, object⟩
  refine ⟨rfl, identityFunction, found, rfl, ?_⟩
  intro a vs related
  cases related with
  | cons head tail =>
    cases tail
    exact ⟨_, computes p head object, head⟩

private theorem callees (ids : ProjectionHeaderClight.Identifiers) :
    CalleesRun applicationProgram Interface.empty ids code identity :=
  identityRuns ids rfl (fun _ h => nomatch h)

private theorem reads : ∀ f xs s t v, identity f xs s t v → ∀ i, t.read i = s.read i := by
  rintro _ _ _ _ _ ⟨_, rfl, _⟩ _
  rfl

private def world (m : Memory.State) : BlockAllocation where
  sourceNext := 0
  targetNext := m.nextBlock
  embedding := ⟨fun _ => .one, (fun h => nomatch h), (fun h => nomatch h)⟩
  digits := DigitTable.witness

private theorem related (ids : ProjectionHeaderClight.Identifiers) (m : Memory.State) :
    AllocationStateRelation ids (fun _ => False) (world m) CertiLean.Runtime.State.empty m where
  sourceNext_eq := rfl
  targetNext_eq := rfl
  sourceWellFormed := ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  avoidsReserved := fun _ _ h => h
  constructors := fun _ _ _ _ _ h => nomatch h

private def two : ClosureApplicationHeaderClight.FixedArity := ⟨2, by decide, by decide⟩

private def runtime := withOverApplications applicationProgram Interface.empty
  (extend applicationProgram Interface.empty)

/-- A genuine `lean_apply_2` from two successive closure placements in
the checked program's initial memory. Both callee executions run the
program's internal identity function. -/
theorem target (ids : ProjectionHeaderClight.Identifiers) :
    ∃ initial inner outer done,
      Global.initialMemory applicationProgram.input = some initial ∧
      closureAllocationMemory initial (code `identity) 1 0 = some inner ∧
      closureAllocationMemory inner (code `identity) 1 0 = some outer ∧
      runtime.externalCall (applyExternal LP64ClightContext.context two)
        [.pointer inner.nextBlock Offset.zero, .pointer initial.nextBlock Offset.zero,
          .long (taggedWord 13)] outer runtime.emptyTrace (.long (taggedWord 13)) done := by
  have initialized : ∃ m, Global.initialMemory applicationProgram.input = some m := ⟨_, rfl⟩
  obtain ⟨initial, init⟩ := initialized
  obtain ⟨_, inner, first, same, _, rel, counts, cells, v⟩ :=
    allocateCountedClosure (n := 1) (code := code) (f := `identity) (saved := []) (targets := [])
      rfl (related ids initial) (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h) .nil (by decide) (by simp [allObjectValues])
  cases same
  obtain ⟨_, outer, second, eq, _, rel', counts', cells', w⟩ :=
    allocateCountedClosure (n := 1) (code := code) (f := `identity) (saved := []) (targets := [])
      rfl rel counts cells (fun _ h => nomatch h) .nil (by decide) (by simp [allObjectValues])
  cases eq
  have runs := (countedApplicationsRefine (callees ids) reads).over (callees ids) reads
  obtain ⟨result, done, later, step, _, _, _, _, _, _, value⟩ :=
    (runs _ _ _ _ _ (.inr source)).2 two rfl _ _ _ _ _ rel' counts' cells'
      (fun _ h => nomatch h) (fun _ h => nomatch h)
      (.cons w (.cons (v.transport (world initial).extend.extend_extends)
        (.cons ⟨.tagged 13 (by decide), trivial⟩ .nil)))
  rw [value.target_unique ⟨.tagged 13 (by decide), trivial⟩] at step
  exact ⟨initial, _, _, done, init, first, second, step⟩

#assert_axioms source sharedSource rejectsSaturation target
#assert_axioms heldApplication CountedApplicationsRefineWith.over CalleesRunWith.of_computesAtEntry

/-! ## Calling a returned function with a proper prefix in a nonempty caller frame -/

namespace Prefix

private def pair : Clight.Function :=
  { identityFunction with parameters := [(aId, identityFunction.returnType),
      (calleeId, identityFunction.returnType)] }

private def program : CheckedProgram where
  input := { applicationInput with
    definitions := [(testId, .function (.internal identityFunction)),
      (calleeId, .function (.internal pair))] }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

private def codes (f : Name) : Concrete.Value :=
  .pointer (if f == `identity then .one else .bit0 .one) Offset.zero

private def initial :=
  ((CertiLean.Runtime.State.empty.allocateClosure `pair 2 []).1.allocateClosure `identity 1 []).1
private def released := initial.eraseObject 1
private def final := (released.allocateClosure `pair 2 [.tagged 13]).1.eraseObject 0
private def direct := directApplicationRuntime program Interface.empty 1

private theorem sourceStep :
    DirectApplications identity 1 (.heap 1) [.heap 0, .tagged 13] initial final (.heap 2) :=
  .inr ⟨1, HeapObject.initialClosure `identity 1 [], `identity, [], [.heap 0], [.tagged 13],
    initial, initial, released, .heap 0, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide, .exclusive rfl rfl, ⟨rfl, rfl, rfl, trivial⟩,
    DirectApplications.exclusivePrefix
      ⟨0, HeapObject.initialClosure `pair 2 [], `pair, 2, [], _, rfl, rfl, rfl, rfl,
        by decide, by decide, by decide, ⟨rfl, by simp [allObjectValues, Value.IsObject]⟩, rfl⟩⟩

/-- This call does need the returned-closure case. -/
private theorem requiresReturn {t v} :
    ¬ DirectApplications identity 0 (.heap 1) [.heap 0, .tagged 13] initial t v := by
  intro applied
  have h := (applied.zero_arity (old := HeapObject.initialClosure `identity 1 []) rfl rfl).1
  exact absurd h (by decide)

/-- The returned closure points to an actual two-argument function. -/
private theorem pairCode :
    (clightModel program direct).findFunction (codes `pair) = some (.internal pair) ∧
    ClightSemantics.functionType pair = calleeFunctionType 2 :=
  ⟨rfl, rfl⟩

private def good (a : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) :=
  EmbeddedClosureHeapRelation a.embedding codes s.heap m

private theorem calls (ids : ProjectionHeaderClight.Identifiers) :
    CalleesRunWith program Interface.empty ids codes identity [good] := by
  refine identityRuns ids rfl ?_
  intro premise member
  obtain rfl := List.mem_singleton.mp member
  exact EmbeddedClosureHeapRelation.keepsPreserveTarget codes

/-- The identity returns a closure of arity two. Applying one remaining
argument allocates another closure and preserves the caller's first
block. Both the call and the allocation run inside the same frame. -/
theorem framed (ids : ProjectionHeaderClight.Identifiers) :
    ∃ m inner outer done later result,
      Global.initialMemory program.input = some m ∧ m.validBlock .one ∧
      closureAllocationMemory m (codes `pair) 2 0 = some inner ∧
      closureAllocationMemory inner (codes `identity) 1 0 = some outer ∧
      direct.externalCall (applyExternal LP64ClightContext.context two)
        [.pointer inner.nextBlock Offset.zero, .pointer m.nextBlock Offset.zero,
          .long (taggedWord 13)] outer direct.emptyTrace result done ∧
      m.AgreesAt done .one ∧ good later final done ∧ later.ValueRelation (.heap 2) result := by
  have initialized : ∃ m, Global.initialMemory program.input = some m ∧ m.validBlock .one :=
    ⟨_, rfl, by change 1 < 3; decide⟩
  obtain ⟨m, init, valid⟩ := initialized
  let frame := RootFrame.WarmWithin (program := program) (runtime := Interface.empty)
    (fun _ _ memory => memory.validBlock .one) (· = .one) m (.const ``Nat [])
    (ClightSemantics.emptyLocalEnvironment _) (world m)
  have inside : frame (world m) CertiLean.Runtime.State.empty m :=
    ⟨⟨fun _ e => e.symm ▸ valid, (fun _ h => nomatch h), Nat.le_refl _, (by nofun)⟩,
      valid, .refl _, .refl _ _⟩
  obtain ⟨_, inner, first, eq, kept, rel, counts, cells, v⟩ :=
    allocateCountedClosure (n := 2) (code := codes) (f := `pair) (saved := []) (targets := [])
      rfl (related ids m) (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h) .nil (by decide) (by simp [allObjectValues])
  cases eq
  obtain ⟨outer, _, second, eq, kept', rel', counts', cells', w⟩ :=
    allocateCountedClosure (n := 1) (code := codes) (f := `identity) (saved := []) (targets := [])
      rfl rel counts cells (fun _ h => nomatch h) .nil (by decide) (by simp [allObjectValues])
  cases eq
  have entered : frame (world m).extend.extend initial outer :=
    RootFrame.WarmWithin.existing
      ((world m).extend_extends.trans (world m).extend.extend_extends) (kept.trans kept') inside
  have framedCalls : CalleesRunWith program Interface.empty ids codes identity [good, frame] :=
    (calls ids).within
  have runs := framedCalls.directApplicationsInFrame
    (scalars := false) (EmbeddedClosureHeapRelation.routeKeeps codes ids).step
      reads (fun _ => ⟨_, _, rfl⟩) 1
  obtain ⟨result, done, later, step, _, _, _, _, _, held, value⟩ :=
    (runs _ _ _ _ _ sourceStep).2 two rfl _ _ _ _ _ rel' counts' cells' (by
      intro premise member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact cells'
      · exact entered) (fun _ h => nomatch h)
      (.cons w (.cons (v.transport (world m).extend.extend_extends)
        (.cons ⟨.tagged 13 (by decide), trivial⟩ .nil)))
  exact ⟨m, _, _, _, _, _, init, valid, first, second, step,
    (held frame (by simp [frame])).2.2.2.agrees .one rfl, held good (by simp), value⟩

#assert_axioms sourceStep requiresReturn pairCode framed DirectApplications.bounded
  countedDirectApplicationsWith ClosureNodes.direct

end Prefix

end CertiLeanTest.Closure.OverApplication
