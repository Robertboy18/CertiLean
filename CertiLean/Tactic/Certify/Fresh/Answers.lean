/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.FreshAnswer
import CertiLean.Source.Claim.TableHeap
import CertiLean.Tactic.Certify.CopiedString
import CertiLean.Tactic.Certify.Calls.Name

/-! # Refinement for any chosen tree of system results -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.FreshAnswers

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (FreshAnswer IntSmall intPayload intObject)

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ghost : MpzGhost} {base : BlockAllocation}

/-- Constructors and big integers can be added beside the counted tie. -/
structure Laws (ghost : MpzGhost) (base : BlockAllocation)
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsAllocation fresh good
  record : ∀ {w m b} {obj : ConstructorImage} {fields : List SourceValue},
    ConstructorScalarRelation fields obj.usizeFields obj.scalarBytes m b →
    fresh w (obj.sourceObject fields) m b
  text : AcceptsCopy fresh
  table : TableKeeps ghost base good

private theorem fields {xs : List SourceValue} {vs : List Value}
    (related : w.ArgumentsRelation xs vs) (objects : CertiLean.Runtime.allObjectValues xs)
    {ptrs : List Value} (pointers : ∀ i, i < w.sourceNext →
      ptrs[i]? = some (.pointer (w.embedding i) Offset.zero)) :
    ∃ fs : List ImageValue, xs = fs.map ImageValue.source ∧
      vs = fs.map (ImageValue.target ptrs) ∧ ∀ f ∈ fs, f.WellFormed w.sourceNext := by
  induction related with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons x v xs vs head tail ih =>
    obtain ⟨fs, rfl, rfl, valid⟩ := ih (fun _ h => objects _ (List.mem_cons_of_mem _ h))
    have one : ∃ f : ImageValue, x = f.source ∧ v = f.target ptrs ∧ f.WellFormed w.sourceNext := by
      cases x with
      | heap i =>
        obtain ⟨lt, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
        exact ⟨.ref i, rfl, by simp [ImageValue.target, pointers i lt], lt⟩
      | tagged n =>
        obtain ⟨small, rfl⟩ := head.bound_of_tagged
        exact ⟨.tagged n, rfl, rfl, small⟩
      | scalar => exact False.elim (objects _ List.mem_cons_self)
    obtain ⟨f, rfl, rfl, ok⟩ := one
    exact ⟨f :: fs, rfl, rfl, by simp [ok]; exact valid⟩

private theorem place (tag : Nat) (fs : List ImageValue) (ptrs : List Value)
    (bytes : List UInt8) (m : Memory.State) :
    Contract.answerRecord tag (fs.map (ImageValue.target ptrs)) bytes m =
      (ConstructorImage.mk tag fs [] bytes).place ptrs m := by
  have same (vs : List Value) :
      ((List.range vs.length).map ImageValue.ref).map (ImageValue.target vs) = vs := by
    refine List.ext_getElem (by simp) fun i _ h => ?_
    simp [ImageValue.target, h]
  simp only [Contract.answerRecord, ConstructorImage.place, same]
  simp only [List.length_map,
    List.length_range, ConstructorImage.allocate]

/-- Placing a constructor with related fields extends the counted world and
preserves all older blocks. The fields can point to objects allocated earlier in this answer. -/
theorem record (laws : Laws ghost base fresh good)
    (rel : AllocationStateRelation ids reserved w s m) (held : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    {tag : Nat} {xs : List SourceValue} {vs : List Value} {bytes : List UInt8}
    (related : w.ArgumentsRelation xs vs) (objects : CertiLean.Runtime.allObjectValues xs)
    (tagFits : tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag)
    (arity : xs.length < CertiLean.RuntimeLimits.lean64.maxCtorFields)
    (fits : bytes.length < CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes) :
    ∃ later, StepsTo (WithCounts 0 good) ids reserved w m later
      (s.allocate (FreshAnswer.record tag xs bytes)).1 (Contract.answerRecord tag vs bytes m) ∧
      later.ValueRelation (.heap s.next) (.pointer m.nextBlock Offset.zero) := by
  let ptrs := (List.range s.next).map fun i => Value.pointer (w.embedding i) Offset.zero
  have len : ptrs.length = s.next := by simp [ptrs]
  have pointers : ∀ i, i < w.sourceNext → ptrs[i]? = some (.pointer (w.embedding i) Offset.zero) :=
    fun i h => by simp [ptrs, rel.sourceNext_eq, h]
  obtain ⟨fs, rfl, rfl, valid⟩ := fields related objects pointers
  rw [place]
  let obj := ConstructorImage.mk tag fs [] bytes
  rw [show FreshAnswer.record tag (fs.map ImageValue.source) bytes =
    obj.sourceObject (fs.map ImageValue.source) by
      simp [FreshAnswer.record, ConstructorImage.sourceObject, obj, ConstructorImage.info,
        CertiLean.Runtime.HeapObject.initialConstructor]]
  have wf : obj.WellFormed ptrs.length :=
    ⟨tagFits, by simpa [obj] using arity, by rw [len, rel.sourceNext_eq]; exact valid,
      by simpa [obj] using fits⟩
  have generated : GeneratedFunctionStateRelation ids CompositeEnvironment.empty
      HeapImage.noLocals w s m :=
    { runtime := { rel with
        avoidsReserved := fun _ _ ⟨_, _, lookup⟩ => by simp [HeapImage.noLocals] at lookup }
      callerLocals := by constructor <;> intros <;> simp_all [HeapImage.noLocals] }
  obtain ⟨later, gen, values, avoids, ext, -⟩ :=
    HeapImage.exists_stateRelation_targetFrom ids [obj] ptrs w s m generated len.symm
      (fun value small => by
        cases value with
        | tagged n => exact ⟨.tagged n small, trivial⟩
        | ref i =>
          have lt : i < w.sourceNext := by rw [← rel.sourceNext_eq, ← len]; exact small
          exact EmbeddedValueRelation.heap_iff.mpr
            ⟨lt, by simp [ImageValue.target, pointers i lt]⟩)
      ⟨wf, trivial⟩
  have kept := obj.preservesExistingBlocks_place ptrs m
  have agrees := fun a o (h : s.heap a = some o) => kept.agrees _ (rel.heapBlockValid h)
  have final : AllocationStateRelation ids reserved later
      (s.allocate (obj.sourceObject (fs.map ImageValue.source))).1 (obj.place ptrs m) :=
    { gen.runtime with avoidsReserved := avoids reserved live rel.avoidsReserved }
  have result : later.ValueRelation (.heap s.next) (.pointer m.nextBlock Offset.zero) := by
    simpa [HeapImage.targetFrom, ImageValue.target, ImageValue.source, ← len] using
      values (.ref s.next) (by simp [ImageValue.WellFormed, len])
  have mapped := (EmbeddedValueRelation.heap_iff.mp result).2
  refine ⟨later, ⟨ext, kept.preservesReservedBlocks live, final,
    held.1.allocate_of_relation rel ext agrees final rfl rfl (show 1 + 0 < 2 ^ 31 by decide),
    laws.keeps rel rfl ext kept.frontierMonotone agrees ?_ held.2⟩, result⟩
  rw [← (Value.pointer.inj mapped).1]
  exact laws.record (obj.scalarRelation_place ptrs m (by simp [obj]))

/-- The counted route has these laws regardless of the operations used by the caller. -/
theorem laws {need : RouteConfig} {code : Name → Value} {strings : Prop}
    (framed : ghost.Framed) :
    Laws ghost.headed base (fun w o m b => RouteTie.Fresh need code strings ghost.headed w o m b true)
      (RouteTie need code strings ghost.headed base) where
  keeps := RouteTie.keepsAllocationWith framed.headed true
  record := by
    intro w m b obj fields scalar
    have h := RouteTie.Fresh.constructor (allocation := w) (need := need) (code := code)
      (strings := strings) (ghost := ghost.headed) (object := obj) (fields := fields) scalar
    exact { released := fun on => (h.released on).withContainers
            scalarHeap := h.scalarHeap }
  text := RouteTie.acceptsCopy
  table := RouteTie.tableKeeps framed

private theorem object {arg : SourceValue} (obj : arg.IsObject) (x : FreshAnswer) (s : CertiLean.Runtime.State) :
    (x.run arg s).2.IsObject := by
  cases x <;> first | exact obj | exact trivial | skip
  rw [FreshAnswer.run]
  split <;> trivial

/-- For each fixed answer, build that very tree, preserving the tie, counts and reserved
blocks. The answer can vary independently from one invocation to the next. -/
theorem execute [route : ghost.Route base] (law : Laws ghost base fresh good)
    (rel : AllocationStateRelation ids reserved w s m) (held : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    {arg : SourceValue} {word : Value} (obj : arg.IsObject) (key : w.ValueRelation arg word)
    (x : FreshAnswer) (fits : x.Fits) :
    ∃ v out later, Contract.Builds ghost word x m v out ∧
      StepsTo (WithCounts 0 good) ids reserved w m later (x.run arg s).1 out ∧
      later.ValueRelation (x.run arg s).2 v := by
  induction x generalizing w s m with
  | argument => exact ⟨_, _, _, .argument, .refl rel held, key⟩
  | tagged n => exact ⟨_, _, _, .tagged, .refl rel held, .tagged n fits, trivial⟩
  | integer i =>
    rw [FreshAnswer.run]
    split
    next small =>
      exact ⟨_, _, _, .small small, .refl rel held, .tagged _
        (Nat.lt_trans (CertiLean.Source.Model.intPayload_lt i) (by decide)), trivial⟩
    next big =>
      have ext := (law.table.tie held.2).1
      obtain ⟨_, out, rfl, allocated, reading, old, count, writable⟩ :=
        (route.satisfiable fun address below => by
          rw [← ext.toBlock_eq below]
          unfold Memory.State.validBlock
          rw [rel.targetNext_eq]
          exact w.embedding.maps_below (Nat.lt_of_lt_of_le below ext.sourceBound)).allocates i
      obtain ⟨steps, ptr⟩ := StepsTo.allocate ((CountsReady.keepsAllocation 0).and law.table.mpz)
        rel held live (CertiLean.Tactic.Header.IntArithRun.intObject_valid i)
        (fun _ _ _ => by simp [intObject]) allocated
        ⟨.one rfl count writable, i, rfl, reading⟩
      exact ⟨_, out, _, .big big ⟨rfl, allocated, reading, old, count, writable⟩, steps, ptr⟩
  | text text =>
    obtain ⟨v, out, later, eq, steps, ptr⟩ :=
      AcceptsCopy.allocate law.keeps law.text rel held live text fits
    exact ⟨v, out, later, .text eq, steps, ptr⟩
  | unary tag x bytes ih =>
    obtain ⟨tagFits, size, fit⟩ := fits
    obtain ⟨v, mid, a, child, st, ptr⟩ := ih rel held live key fit
    obtain ⟨later, done, result⟩ := record law st.relation st.tied
      (fun b h => st.frame.validBlock (live b h)) (.cons ptr .nil)
      (by simp [CertiLean.Runtime.allObjectValues, object obj]) tagFits (by simp only [List.length_cons, List.length_nil]; decide) size
    exact ⟨_, _, later, .unary child, st.trans done, result⟩
  | binary tag x y bytes ix iy =>
    obtain ⟨tagFits, size, fx, fy⟩ := fits
    obtain ⟨v, mid, a, left, st, ptr⟩ := ix rel held live key fx
    obtain ⟨v', last, b, right, st', ptr'⟩ := iy st.relation st.tied
      (fun b h => st.frame.validBlock (live b h)) (BlockAllocation.ValueRelation.transport st.extension key) fy
    have both := st.trans st'
    obtain ⟨later, done, result⟩ := record law st'.relation st'.tied
      (fun b h => both.frame.validBlock (live b h))
      (.cons (BlockAllocation.ValueRelation.transport st'.extension ptr) (.cons ptr' .nil))
      (by simp [CertiLean.Runtime.allObjectValues, object obj]) tagFits (by simp only [List.length_cons, List.length_nil]; decide) size
    exact ⟨_, _, later, .binary left right, both.trans done, result⟩

open CertiLean.Source.Model (AnswerOp)
open CertiLean.Tactic.Certify.StringCall (StringTie)
open Lean.Compiler.LCNF (Decl)

/-- The clock, environment and POSIX path contracts. -/
def entries := AnswerOp.all.map Contract.answerEntry

def callee (op : AnswerOp) : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef LP64ClightContext.context (Contract.answerEntry op).spec

/-- The checked definition lookup for each system call. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : AnswerOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- A call uses only the checked external declaration at the corresponding symbol. -/
def Defined (program : CheckedProgram) : Prop :=
  ∀ (op : AnswerOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
    LP64ClightContext.context.identifier op.symbol = some identifier →
      (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op

/-- Erase the world argument and check the borrowed key of an environment lookup. -/
theorem call [ghost.Route base] (law : Laws ghost base fresh good)
    {op : AnswerOp} {args : List SourceValue} {t : CertiLean.Runtime.State} {r : SourceValue}
    (releases : op = .realpath → ReleasesObjects (WithCounts 0 good))
    (strings : op ≠ .now → ∀ {w s m}, good w s m → @StringTie .constant w s m)
    (step : op.Step args s t r) :
    RuleRefines (WithCounts 0 good) ids ((Contract.answerEntry op).rule ghost)
      (presentBy op.dropped args) s t r := by
  intro reserved w m words rel held live related
  obtain ⟨arg, x, u, t', text, argsOk, allowed, fits, inc, drop, eq⟩ := step
  have input : ∃ word, Contract.AnswerArgs op words m word text ∧ arg.IsObject ∧
      w.ValueRelation arg word := by
    letI : ObjectReading := .constant
    unfold AnswerOp.Args at argsOk
    split at argsOk
    next now =>
      subst op
      obtain ⟨⟨_, rfl⟩, rfl⟩ := argsOk
      cases related
      exact ⟨_, ⟨rfl, rfl⟩, trivial, .tagged 0 (by decide), trivial⟩
    next other =>
      obtain ⟨_, rfl, key⟩ := argsOk
      have mask : op.dropped = [false, true] := by cases op <;> first | rfl | contradiction
      rw [mask] at related
      cases related with
      | cons head tail =>
        cases tail
        refine ⟨_, ?_, ?_, head⟩
        · rw [Contract.AnswerArgs, ite_eq_right other]
          exact ⟨rfl, key.holds (strings other held.2) head⟩
        · obtain ⟨_, _, _, _, _, rfl, -⟩ := key
          trivial
  obtain ⟨word, argOk, obj, key⟩ := input
  have first : ∃ mid, (if x.retains then Contract.IncrementWord m word mid else mid = m) ∧
      StepsTo (WithCounts 0 good) ids reserved w m w u mid := by
    split at inc
    next yes =>
      obtain ⟨mid, steps, raised⟩ := StepsTo.exists_increment law.table.increment rel held key inc
      exact ⟨mid, by rw [ite_eq_left yes]; exact raised.runs, steps⟩
    next no =>
      subst u
      exact ⟨m, by rw [ite_eq_right no], .refl rel held⟩
  obtain ⟨mid, raised, st⟩ := first
  have second : ∃ last, (if op = .realpath then Contract.DecrementWord mid word last else last = mid) ∧
      StepsTo (WithCounts 0 good) ids reserved w mid w t' last := by
    split at drop
    next yes =>
      simp only [ite_eq_left yes]
      exact (releases yes).exists_decrementWord st.relation st.tied key obj drop
    next no =>
      subst t'
      exact ⟨mid, by rw [ite_eq_right no], .refl st.relation st.tied⟩
  obtain ⟨last, given, st'⟩ := second
  have both := st.trans st'
  obtain ⟨v, out, later, built, steps, ptr⟩ := execute law both.relation both.tied
    (fun b h => both.frame.validBlock (live b h)) obj key x fits
  rw [eq] at steps ptr
  exact ⟨v, later, out, ⟨word, x, mid, last, text, argOk, allowed, fits, raised, given, built⟩,
    both.trans steps, ptr⟩

/-- Every source answer is matched by a call returning that same answer in related
memory, in every program with the indicated declarations. -/
theorem callsRefineAt [ghost.Route base] (law : Laws ghost base fresh good)
    {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (defined : Defined program)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (access : ∀ (op : AnswerOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
      (identifier, .function fundef) ∈ program.input.definitions →
      (op = .realpath → ReleasesObjects (WithCounts 0 good)) ∧
      (op ≠ .now → ∀ {w s m}, good w s m → @StringTie .constant w s m))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable AnswerOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt AnswerOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R := by
  refine TableCallsRefineAt.of_runs (q := primitives) callee
    (fun op => (Contract.answerEntry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun op _ _ _ _ step => (AnswerOp.Step.frame (op := op) step).1)
    (fun _ _ _ _ _ => id) defined closed ?_
  intro op id fn named member _ _ _ _ _ step typed
  obtain ⟨releases, strings⟩ := access op id fn named member
  have mem : Contract.answerEntry op ∈ entries := List.mem_map_of_mem (AnswerOp.mem_all op)
  exact ((call (op := op) law releases strings step).externalCallRunAt available mem
    typed).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.FreshAnswers
