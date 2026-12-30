/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.Route.Object

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-! # Every foreign call has a run that meets all premises

`exists_run`: for each row of `Source.Model.foreignCalls` and every held heap there are a later held
heap, arguments of the declared types and an answer that meet the premises of the source step, of the
state relation, of the tie of the counted route and of the C contract together. So no rule of the table
is vacuous. The arguments are built one after the other, by the allocations of `Fresh.Foreign`. The
answer is the sample of the declared result type.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

namespace Answer

/-- Every object of the heap lies below the next address. -/
def Below (s : State) : Prop := ∀ a o, s.heap a = some o → a < s.next

/-- The later heap has every object of the earlier one. -/
def Keeps (s t : State) : Prop := ∀ a o, s.heap a = some o → t.heap a = some o

theorem allocate_below {s : State} (o : HeapObject) (below : Below s) :
    Below (s.allocate o).1 ∧ Keeps s (s.allocate o).1 := by
  refine ⟨fun a p found => ?_, fun a p found => ?_⟩
  · rcases Heap.insert_cases found with ⟨rfl, -⟩ | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (below a p old)
  · exact (Heap.insert_other _ _ _ _ (Nat.ne_of_lt (below a p found))).trans found

mutual

/-- Building an answer keeps every object of the heap. -/
theorem run_keeps (args : List Value) : ∀ (x : Answer) {s : State}, Below s →
    Below (x.run args s).1 ∧ Keeps s (x.run args s).1
  | .argument _, _, below | .scalar _, _, below | .tagged _, _, below => ⟨below, fun _ _ h => h⟩
  | .integer _, _, below | .natural _, _, below => by
    rw [run]
    split
    · exact ⟨below, fun _ _ h => h⟩
    · exact allocate_below _ below
  | .text _, _, below | .bytes _ _, _, below | .external .., _, below | .task _, _, below =>
    allocate_below _ below
  | .promise _, _, below =>
    have task := allocate_below (taskObject false .promised) below
    have last := allocate_below _ task.1
    ⟨last.1, fun a o h => last.2 a o (task.2 a o h)⟩
  | .node _ xs _, _, below | .array _ xs, _, below =>
    have rest := runs_keeps args xs below
    have last := allocate_below _ rest.1
    ⟨last.1, fun a o h => last.2 a o (rest.2 a o h)⟩

/-- Building the trees of a list keeps every object of the heap. -/
private theorem runs_keeps (args : List Value) : ∀ (xs : List Answer) {s : State}, Below s →
    Below (runs args xs s).1 ∧ Keeps s (runs args xs s).1
  | [], _, below => ⟨below, fun _ _ h => h⟩
  | x :: xs, _, below =>
    have head := run_keeps args x below
    have tail := runs_keeps args xs head.1
    ⟨tail.1, fun a o h => tail.2 a o (head.2 a o h)⟩

end

mutual

/-- A tree that the heap spells is spelled by every heap with the same objects and more. -/
theorem At.mono {s t : State} (keeps : Keeps s t) : ∀ {x : Answer} {v : Value}, x.At s v → x.At t v
  | .scalar _, _, h | .tagged _, _, h => h
  | .integer _, _, h | .natural _, _, h => by
    rw [At] at h ⊢
    split at h
    next small => rwa [ite_eq_left small]
    next big =>
      obtain ⟨a, o, rfl, found, payload⟩ := h
      rw [ite_eq_right big]
      exact ⟨a, o, rfl, keeps a o found, payload⟩
  | .text _, _, ⟨a, o, size, capacity, length, eq, found, payload⟩ =>
    ⟨a, o, size, capacity, length, eq, keeps a o found, payload⟩
  | .bytes .., _, ⟨a, o, size, capacity, eq, found, payload⟩ =>
    ⟨a, o, size, capacity, eq, keeps a o found, payload⟩
  | .node .., _, ⟨a, o, vs, eq, found, tag, payload, children⟩ =>
    ⟨a, o, vs, eq, keeps a o found, tag, payload, AllAt.mono keeps children⟩
  | .array .., _, ⟨a, o, size, capacity, vs, eq, found, payload, children⟩ =>
    ⟨a, o, size, capacity, vs, eq, keeps a o found, payload, AllAt.mono keeps children⟩

/-- The trees of a list stay spelled. -/
theorem AllAt.mono {s t : State} (keeps : Keeps s t) : ∀ {xs : List Answer} {vs : List Value},
    AllAt s xs vs → AllAt t xs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨head, tail⟩ => ⟨At.mono keeps head, AllAt.mono keeps tail⟩

end

mutual

/-- **The heap spells an answer that was built in it**, when the answer shares no argument and has no
external object. -/
theorem run_at (args : List Value) : ∀ (x : Answer) {s : State}, Below s → x.kept = [] →
    x.opens = false → x.At (x.run args s).1 (x.run args s).2
  | .argument _, _, _, shares, _ => by simp [kept] at shares
  | .external .., _, _, _, opens | .task _, _, _, _, opens | .promise _, _, _, _, opens => by
    simp [Answer.opens] at opens
  | .scalar _, _, _, _, _ | .tagged _, _, _, _, _ => rfl
  | .integer _, _, _, _, _ | .natural _, _, _, _, _ => by
    rw [run, At]
    split
    next small => rfl
    next big => exact ⟨_, _, rfl, Heap.insert_self _ _ _, rfl⟩
  | .text _, _, _, _, _ => ⟨_, _, _, _, _, rfl, Heap.insert_self _ _ _, rfl⟩
  | .bytes .., _, _, _, _ => ⟨_, _, _, _, rfl, Heap.insert_self _ _ _, rfl⟩
  | .node _ xs _, _, below, shares, opens =>
    have rest := runs_at args xs below (by rwa [kept] at shares) (by rwa [Answer.opens] at opens)
    ⟨_, _, _, rfl, Heap.insert_self _ _ _, rfl, rfl,
      rest.mono (allocate_below _ (runs_keeps args xs below).1).2⟩
  | .array _ xs, _, below, shares, opens =>
    have rest := runs_at args xs below (by rwa [kept] at shares) (by rwa [Answer.opens] at opens)
    ⟨_, _, _, _, _, rfl, Heap.insert_self _ _ _, rfl,
      rest.mono (allocate_below _ (runs_keeps args xs below).1).2⟩

/-- The heap spells the trees of a list that were built in it. -/
private theorem runs_at (args : List Value) : ∀ (xs : List Answer) {s : State}, Below s →
    allKept xs = [] → anyOpens xs = false → AllAt (runs args xs s).1 xs (runs args xs s).2
  | [], _, _, _, _ => trivial
  | x :: xs, _, below, shares, opens => by
    rw [allKept, List.append_eq_nil_iff] at shares
    rw [anyOpens, Bool.or_eq_false_iff] at opens
    exact ⟨(run_at args x below shares.1 opens.1).mono
        (runs_keeps args xs (run_keeps args x below).1).2,
      runs_at args xs (run_keeps args x below).1 shares.2 opens.2⟩

end

end Answer

namespace ForeignParam

/-- Witness the first compiled constructor layout with zero payloads.
This witnesses representation. A particular runtime restricts which inputs
and results go together through its answer relation. -/
def treeSample (layouts : List (Nat × Nat)) : Shape :=
  match layouts with
  | (objects, bytes) :: _ =>
    if objects == 0 && bytes == 0 then .nullary 0
    else .node 0 (List.replicate objects .natural) (List.replicate bytes (1, 256))
  | [] => .nullary 0

/-- What the function reads at a sample argument for the parameter. It is the tree of this argument, except that the
sample of a borrowed task is one without a value. The sample for a new task is a tagged value, and an object that the
event loop can get is released. -/
def sample : ForeignParam → Answer
  | .erased | .given | .task => .tagged 0
  | .borrowedData layouts => (treeSample layouts).sample
  | .scalar kind _ => .scalar (kind.of 0)
  | .borrowed shape | .owned shape => shape.sample
  | .sent shape => .node 0 [shape.sample] []
  | .handle shared => .external 0 shared

/-- A heap with the same objects and more has the same argument. -/
theorem Reads.mono {s t : State} (keeps : Answer.Keeps s t) {p : ForeignParam} {v : Value} {x : Answer}
    (reads : p.Reads s v x) : p.Reads t v x := by
  cases p with
  | erased => exact reads.elim
  | scalar => exact reads
  | given => exact reads.imp_right (·.imp_right fun ⟨same, a, o, state, eq, found, rest⟩ =>
      ⟨same, a, o, state, eq, keeps a o found, rest⟩)
  | task =>
    obtain ⟨a, o, state, rfl, found, rest⟩ := reads
    exact ⟨a, o, state, rfl, keeps a o found, rest⟩
  | borrowedData =>
    exact ⟨reads.1, reads.2.1, reads.2.2.mono keeps⟩
  | borrowed | owned => exact ⟨reads.1, reads.2.mono keeps⟩
  | sent => exact reads.imp fun _ ⟨which, has, held⟩ => ⟨which, has, held.mono keeps⟩
  | handle =>
    obtain ⟨a, o, cls, data, rfl, found, rest⟩ := reads
    exact ⟨a, o, cls, data, rfl, keeps a o found, rest⟩

/-- The sample can be built and has the type of the parameter. A released argument is a string, a number or an array
without elements. -/
def good : ForeignParam → Bool
  | .erased | .given | .task => true
  | .borrowedData layouts =>
    let shape := treeSample layouts
    (shape.good && !shape.any Shape.isOpaque) && hasLayout layouts shape.sample
  | .scalar _ count => decide (0 < count)
  | .borrowed shape => shape.good && !shape.any Shape.isOpaque
  | .owned shape => (shape matches .text | .natural)
  | .sent shape => (shape matches .array none _) && shape.good && !shape.any Shape.isOpaque
  | .handle _ => true

end ForeignParam

/-- The sample of a checked shape shares no argument. -/
theorem Shape.sample_kept {shape : Shape} (ok : shape.good = true) : shape.sample.kept = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun i inside => nomatch (sample_has [] ok).1.shared i inside

/-- **The samples of every row meet its premises**: the arguments can be built, at most one is
released, and the result type has a sample. -/
theorem ForeignOp.samples (op : ForeignOp) : op.1.params.all ForeignParam.good = true ∧
    (op.1.visible.filter ForeignParam.isOwned).length ≤ 1 ∧ op.1.result.good = true := by
  have all := op.check (p := fun c => c.params.all ForeignParam.good &&
    decide ((c.visible.filter ForeignParam.isOwned).length ≤ 1) && c.result.good) (by decide +kernel)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using all

namespace ForeignCall

/-- What the functions of the table read at the samples. -/
def inputs (c : ForeignCall) : List Answer := c.visible.map ForeignParam.sample

/-- One answer of every row: the sample of its result type on the samples of its parameters. The calling thread is
alone. -/
def sampleAnswers : ForeignAnswers where
  has c inputs x := inputs = c.inputs ∧ x = c.result.sample
  others _ := Interleaving.Alone

/-- The six rows with conditions of their own allow the sample of their result type: no value in the
environment, the time zero, a file with no contents, an empty path, the product of two zeros and a zero cached word. -/
theorem narrow_sample (op : ForeignOp) : op.1.Narrow op.1.inputs op.1.result.sample := by
  have check (name : Lean.Name) (p : List Answer → Answer → Bool)
      (all : (foreignCalls.all fun c => c.name != name || p c.inputs c.result.sample) = true)
      (same : op.1.name = name) : p op.1.inputs op.1.result.sample = true := by
    simpa [same] using op.check all
  have plain {other : Answer → Prop} (holds : other op.1.result.sample)
      (one : (match op.1.inputs with | [.text ""] => true | _ => false) = true) :
      ∀ path, op.1.inputs = [.text path] → OnPath path other op.1.result.sample := by
    intro path eq
    rw [eq] at one
    split at one
    next h =>
      cases h
      rw [OnPath, ite_eq_right (by rw [String.contains_char_eq]; decide)]
      exact holds
    · cases one
  unfold Narrow
  split
  next same =>
    have shown := check ``IO.getEnv (fun _ x => match x with | .tagged 0 => true | _ => false)
      (by decide +kernel) same
    split at shown
    next eq => exact fun _ _ => .inl eq
    · cases shown
  split
  next same =>
    have shown := check ``Std.Time.Timestamp.now (fun _ x => match x with
      | .node 0 [.node 0 [.integer 0, .integer 0] []] [] => true
      | _ => false) (by decide +kernel) same
    split at shown
    next eq => exact ⟨0, eq⟩
    · cases shown
  split
  next same =>
    have shown := check ``System.FilePath.metadata (fun inputs x =>
      (match inputs with | [.text ""] => true | _ => false) && (match x with
      | .node 0 [.node 0 [.node 0 [.integer 0] [0, 0, 0, 0], .node 0 [.integer 0] [0, 0, 0, 0]]
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] [] => true
      | _ => false)) (by decide +kernel) same
    obtain ⟨one, shown⟩ := Bool.and_eq_true_iff.mp shown
    refine plain (.inl ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0, by decide, ?_⟩) one
    split at shown
    next eq => exact eq
    · cases shown
  split
  next same =>
    have shown := check ``IO.FS.realPath (fun inputs x =>
      (match inputs with | [.text ""] => true | _ => false) && (match x with
      | .node 0 [.text ""] [] => true
      | _ => false)) (by decide +kernel) same
    obtain ⟨one, shown⟩ := Bool.and_eq_true_iff.mp shown
    refine plain (.inl ⟨"", ?_⟩) one
    split at shown
    next eq => exact eq
    · cases shown
  split
  next same =>
    have shown := check ``UInt64.mulMod (fun inputs x => match inputs, x with
      | [.scalar (.uint64 0), .scalar (.uint64 0), .scalar (.uint64 0)], .scalar (.uint64 0) => true
      | _, _ => false) (by decide +kernel) same
    split at shown
    next h e => rw [h, e]; rfl
    · cases shown
  split
  next same =>
    have shown := check ``Lean.Expr.data (fun inputs x => match inputs, x with
      | [.node _ _ [0, 0, 0, 0, 0, 0, 0, 0]], .scalar (.uint64 0) => true
      | _, _ => false) (by decide +kernel) same
    split at shown
    next h e => rw [h, e]; rfl
    · cases shown
  trivial

end ForeignCall

end CertiLean.Source.Model

namespace CertiLean.CompCert.V318.Concrete.Runtime.ForeignCalls

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EndToEnd
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall ForeignOp ForeignParam Shape)
open CertiLean.Runtime (ShareRun SynchronousRelease SynchronousReleaseStep)

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
  {need : RouteNeeds} {code : Name → Value} {strings : Prop}

/-- A string, a number or an array without elements has a release, whatever its count. -/
private theorem released_exists {p : ForeignParam} (good : p.good = true) (owned : p.isOwned = true)
    {v : SourceValue} {x : Answer} (wellFormed : s.WellFormed CertiLean.RuntimeLimits.lean64)
    (reads : p.Reads s v x) (sample : x = p.sample) : ∃ t, SynchronousRelease [v] s [] t := by
  have leaf {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} (found : s.heap a = some o)
      (children : o.payload.synchronousChildren? = some []) :
      ∃ t, SynchronousRelease [.heap a] s [] t := by
    have live := (wellFormed.validObjects a o found).1
    cases next : o.header.references.decrementNonfinal with
    | some later => exact ⟨_, .tail (.nonfinal found next) (.refl _ _)⟩
    | none =>
      refine ⟨_, .tail (.final found ?_ children) (.refl _ _)⟩
      generalize o.header.references = count at live next
      match count, live, next with
      | .singleThreaded 1, _, _ => exact .singleThreaded
      | .multiThreaded 1, _, _ => exact .multiThreaded
  cases p with
  | owned shape =>
    cases shape with
    | text =>
      subst sample
      obtain ⟨a, o, _, _, _, rfl, found, payload⟩ := reads.2
      exact leaf found (by rw [payload]; rfl)
    | natural =>
      subst sample
      have eq : v = .tagged 0 := reads.2
      subst eq
      exact ⟨_, .tail (.tagged _ _ _) (.refl _ _)⟩
    | _ => cases good
  | sent shape =>
    cases shape with
    | array length element =>
      cases length with
      | some => cases good
      | none =>
        obtain ⟨y, which, -, held⟩ := reads
        obtain rfl : y = .array 0 [] := by
          rcases which with eq | eq <;> cases eq.symm.trans sample
          first | rfl | simp [Shape.sample]
        obtain ⟨_, _, _, _, vs, rfl, found, payload, each⟩ := held
        cases vs with
        | nil => exact leaf found (by rw [payload]; rfl)
        | cons => exact each.elim
    | _ => cases good
  | _ => cases owned

/-- **An argument of each type can be built** in every held heap, as an object with one reference. The one for a new
task is a tagged value. -/
private theorem argument_exists {p : ForeignParam} (ok : p.good = true)
    (held : HeapHeld need code strings reserved w s m) :
    ∃ value word later t out, HeapHeld need code strings reserved later t out ∧ w.Extends later ∧
      Answer.Keeps s t ∧ later.ValueRelation value word ∧ (p.gives p.sample = true → value = .tagged 0) ∧
      (p.isErased = false → p.Reads t value p.sample) := by
  have below := held.wellFormed.heapBelowNext
  have build (x : Answer) (kept : x.kept = []) (fits : x.Fits) :
      ∃ word later out, HeapHeld need code strings reserved later (x.run [] s).1 out ∧
        w.Extends later ∧ later.ValueRelation (x.run [] s).2 word := by
    have tie := held.tieHeld dispatcherIds
    obtain ⟨word, later, out, steps, related⟩ := exists_answer
      (laws (MpzGhost.withMalloc_framed _ _)) tie.relation ⟨tie.counts, tie.tied⟩ held.reservedValid
      kept fits
    exact ⟨word, later.withDigits w.digits, out, steps.heapHeld held.reservedValid, steps.extension, related⟩
  have shaped {shape : Shape} (ok : (shape.good && !shape.any Shape.isOpaque) = true) :
      ∃ value word later t out, HeapHeld need code strings reserved later t out ∧ w.Extends later ∧
        Answer.Keeps s t ∧ later.ValueRelation value word ∧
        shape.Has [] shape.sample ∧ shape.sample.At t value := by
    obtain ⟨ok, closed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨has, fits⟩ := Shape.sample_has [] ok
    have kept := Shape.sample_kept ok
    have opens : shape.sample.opens = false := Bool.eq_false_iff.mpr fun on => by
      rw [has.opens on] at closed
      cases closed
    obtain ⟨word, later, out, held', ext, related⟩ := build shape.sample kept fits
    exact ⟨_, word, later, _, out, held', ext, (Answer.run_keeps _ _ below).2, related, has,
      Answer.run_at _ _ below kept opens⟩
  cases p with
  | erased =>
    exact ⟨.tagged 0, _, w, s, m, held, .refl _, fun _ _ h => h, ⟨.tagged 0 (by decide), trivial⟩,
      nofun, nofun⟩
  | given =>
    exact ⟨.tagged 0, _, w, s, m, held, .refl _, fun _ _ h => h, ⟨.tagged 0 (by decide), trivial⟩,
      fun _ => rfl, fun _ => ⟨trivial, .inl rfl⟩⟩
  | task =>
    obtain ⟨word, later, out, held', ext, related⟩ := build (.task false) rfl trivial
    exact ⟨_, word, later, _, out, held', ext, (Answer.run_keeps [] _ below).2, related, nofun,
      fun _ => ⟨_, _, _, rfl, CertiLean.Runtime.Heap.insert_self _ _ _, ⟨_, rfl⟩, rfl, rfl⟩⟩
  | scalar kind count =>
    exact ⟨.scalar (kind.of 0), _, w, s, m, held, .refl _, fun _ _ h => h,
      ⟨valueRelation_scalarValue _ _, trivial⟩, nofun, fun _ => ⟨0, of_decide_eq_true ok, rfl, rfl⟩⟩
  | borrowedData layouts =>
    obtain ⟨built, layout⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨value, word, later, t, out, held, ext, keeps, related, has, read⟩ :=
      shaped (shape := ForeignParam.treeSample layouts) built
    exact ⟨value, word, later, t, out, held, ext, keeps, related, nofun,
      fun _ => ⟨layout, ⟨_, has⟩, read⟩⟩
  | borrowed shape =>
    obtain ⟨value, word, later, t, out, held, ext, keeps, related, reads⟩ := shaped ok
    exact ⟨value, word, later, t, out, held, ext, keeps, related, nofun, fun _ => reads⟩
  | owned shape =>
    obtain ⟨value, word, later, t, out, held, ext, keeps, related, reads⟩ := shaped (shape := shape)
      (by cases shape <;> first | rfl | cases ok)
    exact ⟨value, word, later, t, out, held, ext, keeps, related, nofun, fun _ => reads⟩
  | sent shape =>
    simp only [ForeignParam.good, Bool.and_eq_true, and_assoc] at ok
    obtain ⟨value, word, later, t, out, held, ext, keeps, related, reads⟩ := shaped (shape := shape)
      (Bool.and_eq_true_iff.mpr ok.2)
    exact ⟨value, word, later, t, out, held, ext, keeps, related, nofun,
      fun _ => ⟨_, .inl rfl, reads.1, reads.2⟩⟩
  | handle shared =>
    obtain ⟨word, later, out, held', ext, related⟩ := build (.external 0 shared) rfl (.inr rfl)
    exact ⟨_, word, later, _, out, held', ext, (Answer.run_keeps [] _ below).2, related,
      nofun, fun _ => ⟨_, _, 0, 0, rfl, CertiLean.Runtime.Heap.insert_self _ _ _, rfl, rfl, rfl⟩⟩

/-- **Arguments for a list of parameters can be built** in every held heap. In each later heap with the
same objects the function reads the samples there, and in every state the ones for a new task are shared
without a change. -/
private theorem arguments_exist : ∀ (ps : List ForeignParam), ps.all ForeignParam.good = true →
    ∀ {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State},
      HeapHeld need code strings reserved w s m →
      ∃ values args words later t out, HeapHeld need code strings reserved later t out ∧
        w.Extends later ∧ Answer.Keeps s t ∧ later.ArgumentsRelation args words ∧
        (∀ u, ShareRun u (ForeignCall.takes ForeignParam.gives (ps.filter fun p => !p.isErased)
          ((ps.filter fun p => !p.isErased).map ForeignParam.sample) args) u) ∧
        ∀ u, Answer.Keeps t u → ForeignCall.Reads u ps values args
          ((ps.filter fun p => !p.isErased).map ForeignParam.sample)
  | [], _, _, _, _, held =>
    ⟨[], [], [], _, _, _, held, .refl _, fun _ _ h => h, .nil, fun _ => .done, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | p :: ps, ok, _, _, _, held => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨value, word, _, _, _, held, first, keeps, related, plain, reads⟩ := argument_exists ok.1 held
    obtain ⟨values, args, words, later, t, out, held, rest, more, relateds, shares, reads'⟩ :=
      arguments_exist ps ok.2 held
    have keep : Answer.Keeps _ t := fun a o h => more a o (keeps a o h)
    cases erased : p.isErased with
    | true =>
      rw [List.filter_cons_of_neg (by rw [erased]; decide)]
      refine ⟨value :: values, args, words, later, t, out, held, first.trans rest, keep, relateds, shares,
        fun u later => ⟨_, _, rfl, ?_⟩⟩
      rw [erased]
      exact reads' u later
    | false =>
      rw [List.filter_cons_of_pos (by rw [erased]; rfl)]
      refine ⟨value :: values, value :: args, word :: words, later, t, out, held, first.trans rest,
        keep, .cons (.transport rest related) relateds, fun u => ?_, fun u later => ⟨_, _, rfl, ?_⟩⟩
      · rw [ForeignCall.takes, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons]
        cases on : p.gives p.sample with
        | true =>
          simp only [on, ite_true]
          rw [plain on]
          exact .tagged (shares u)
        | false =>
          simp only [on, ite_false, Bool.false_eq_true]
          exact shares u
      rw [erased, List.map_cons]
      exact ⟨_, _, _, rfl, rfl, (reads erased).mono fun a o h => later a o (more a o h), reads' u later⟩

/-- The arguments at the samples have a release, when at most one is owned. -/
private theorem releases_exist (wellFormed : s.WellFormed CertiLean.RuntimeLimits.lean64) :
    ∀ {ps : List ForeignParam} {values args : List SourceValue}, ps.all ForeignParam.good = true →
      ForeignCall.Reads s ps values args ((ps.filter fun p => !p.isErased).map ForeignParam.sample) →
      ((ps.filter fun p => !p.isErased).filter ForeignParam.isOwned).length ≤ 1 →
      ∃ t, ForeignCall.Releases (ForeignCall.takes ForeignParam.releases (ps.filter fun p => !p.isErased)
        ((ps.filter fun p => !p.isErased).map ForeignParam.sample) args) s t
  | [], _, _, _, _, _ => ⟨s, rfl⟩
  | p :: ps, _, _, ok, ⟨_, _, _, more⟩, few => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    cases erased : p.isErased with
    | true =>
      rw [erased] at more
      rw [List.filter_cons_of_neg (by rw [erased]; decide)] at more few ⊢
      exact releases_exist wellFormed ok.2 more few
    | false =>
      rw [erased] at more
      rw [List.filter_cons_of_pos (by rw [erased]; rfl)] at more few ⊢
      obtain ⟨args, x, inputs, rfl, same, one, more⟩ := more
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      cases on : p.isOwned with
      | true =>
        rw [List.filter_cons_of_pos on, List.length_cons] at few
        have none := List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ few))
        obtain ⟨t, released⟩ := released_exists ok.1 on wellFormed one rfl
        have taken : p.releases p.sample = true := by cases p <;> first | rfl | cases on
        have rest := ForeignCall.takes_eq_nil (p := ForeignParam.releases) (may := ForeignParam.isOwned)
          (fun _ _ => ForeignParam.isOwned_of_releases) (Bool.eq_false_iff.mpr fun some_ => by
            obtain ⟨q, inside, owned⟩ := List.any_eq_true.mp some_
            exact List.filter_eq_nil_iff.mp none q inside owned)
          ((ps.filter fun p => !p.isErased).map ForeignParam.sample) args
        refine ⟨t, ?_⟩
        rw [ForeignCall.takes] at rest ⊢
        rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons]
        simp only [taken, ite_true]
        rw [rest]
        exact ⟨t, released, rfl⟩
      | false =>
        have kept : p.releases p.sample = false :=
          Bool.eq_false_iff.mpr fun taken => by rw [ForeignParam.isOwned_of_releases taken] at on; cases on
        rw [List.filter_cons_of_neg (by rw [on]; decide)] at few
        rw [ForeignCall.takes, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons]
        simp only [kept, ite_false, Bool.false_eq_true]
        exact releases_exist wellFormed ok.2 more few

/-- **Every row is supported at its own switches.** -/
theorem supports_needs (op : ForeignOp) : supports (needs op.1) op.1 = true :=
  op.check (p := fun c => supports (needs c) c) (by decide +kernel)

/-- **Every row has a call that meets all premises together**, for all answers `gives` with the sample of
the row, such as `ForeignCall.sampleAnswers`. From every held heap at the switches of the row there are a
later one and arguments of the declared types there, such that the source has a step of the call and the C
contract has the call at related words. The premises of `call` on the heap (the state relation, the counts
and the tie) hold at every held heap (`HeapHeld.tieHeld`). -/
theorem exists_run (op : ForeignOp) {gives : ForeignAnswers}
    (given : gives.has op.1 op.1.inputs op.1.result.sample)
    (held : HeapHeld (needs op.1) code True reserved w s m) :
    ∃ (later : BlockAllocation) (t u : CertiLean.Runtime.State) (out last : Memory.State)
      (values : List SourceValue) (r : SourceValue) (words : List Value) (v : Value),
      HeapHeld (needs op.1) code True reserved later t out ∧ w.Extends later ∧ Answer.Keeps s t ∧
        later.ArgumentsRelation (presentBy op.1.dropped values) words ∧ op.1.Step gives values t u r ∧
        (Contract.foreignEntry gives op.1).rule (MpzGhost.withMalloc later t.heap).headed words out v
          last := by
  obtain ⟨ok, few, result⟩ := op.samples
  have on := supports_needs op
  obtain ⟨values, args, words, later, t, out, held, ext, keeps, related, shares, reads⟩ :=
    arguments_exist op.1.params ok held
  have reads := reads t fun _ _ h => h
  obtain ⟨has, fits⟩ := Shape.sample_has op.1.strings result
  obtain ⟨u, released⟩ := releases_exist held.wellFormed ok reads few
  have kept : op.1.result.sample.kept = [] := Shape.sample_kept result
  have step : op.1.Step gives values t _ _ := ⟨args, _, _, t, u, u, reads, has,
    ⟨given, ForeignCall.narrow_sample op⟩, fits, by rw [kept]; exact .nil _, released, shares u, rfl⟩
  have tie := held.tieHeld dispatcherIds
  have words' : later.ArgumentsRelation (presentBy op.1.dropped values) words := by
    rw [show presentBy op.1.dropped values = args from present reads]
    exact related
  obtain ⟨_, -, each⟩ := call (ids := dispatcherIds)
    (laws (code := code) (strings := True) (base := later) (MpzGhost.withMalloc_framed later t.heap))
    (access (MpzGhost.withMalloc_framed later t.heap) on fun _ => trivial) step
  obtain ⟨⟨v, last, ran⟩, -⟩ := each tie.relation ⟨tie.counts, tie.tied⟩ held.reservedValid words'
  exact ⟨later, t, _, out, last, values, _, words, v, held, ext, keeps, words', step, ran.1⟩

/-- The instance over the empty heap of any memory, at any table of digits. -/
theorem exists_run_initial (op : ForeignOp) (code : Name → Value) (initial : Memory.State)
    {digits : DigitTable} :
    HeapHeld (needs op.1) code True initial.validBlock (BlockAllocation.entry initial.nextBlock digits)
      .empty initial :=
  ⟨rfl, rfl, ⟨nofun, nofun⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => h, nofun⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ForeignCalls
