/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Text
public import CertiLean.Tactic.Certify.Built.ArgumentGraph

/-! # Constructing a caller from a replayed persistent heap -/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim

open CertiLean.Runtime (HeapObject State Value Payload RefCount SpecialTag Text)
open CertiLean.Source.Model (CapacityFits arrayObject)

namespace Graph

/-- An object field is a small tagged word or an edge to an earlier allocation. -/
def edge (next : Nat) : SourceValue → Bool
  | .tagged n => decide (n < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64)
  | .heap i => decide (i < next)
  | .scalar _ => false

/-- A successful edge check supplies the fields of the next allocation. -/
theorem fields {s : State} {vs : List SourceValue} (ok : vs.all (edge s.next) = true) :
    ArgumentGraph.Fields s vs := by
  intro v mem
  have valid := List.all_eq_true.mp ok v mem
  cases v <;> simp [edge] at valid <;> exact valid

/-- The size checks of a constructor, including its scalar area. -/
def ctor (tag : Nat) (fields : List SourceValue) (words : List UInt64) (bytes : List UInt8) :
    CtorInfo where
  name := .anonymous
  cidx := tag
  size := fields.length
  usize := words.length
  ssize := bytes.length

/-- Check one object against the allocation rules, including its reference count. -/
def nodeWith (extended : Bool) (i : Nat) (o : HeapObject) : Bool :=
  match o.header.references with
  | .uncounted =>
    match o.payload with
    | .constructor vs us bs =>
      let limits := RuntimeLimits.lean64
      o.header.other == vs.length && decide (o.header.tag ≤ limits.maxCtorTag) &&
        decide (vs.length < limits.maxCtorFields) &&
        decide (limits.wordBytes * us.length + bs.length < limits.maxCtorScalarBytes) &&
        vs.all (edge i)
    | .array sz cap vs =>
      o.header.tag == SpecialTag.array.encode && o.header.other == 0 && sz == vs.length &&
        decide (24 + 8 * cap < 2 ^ 64) && decide (vs.length ≤ cap) && vs.all (edge i)
    | .scalarArray w sz cap bytes =>
      extended && o.header.tag == SpecialTag.scalarArray.encode && o.header.other == w &&
        decide (w < 128) && bytes.length == w * sz && decide (sz ≤ cap) &&
        decide (24 + w * cap < 2 ^ 64)
    | .string sz cap len bytes =>
      match Text.ofBytes? bytes with
      | none => false
      | some t =>
        o.header.tag == SpecialTag.string.encode && o.header.other == 0 &&
          sz == t.size + 1 && decide (sz ≤ cap) && (extended || cap == sz) &&
          len == t.length && decide (32 + cap < UInt64.size)
    | _ => false
  | _ => false

/-- The argument graph check excludes packed arrays. In particular, the
callback graph needs no assumptions on separate byte storage. -/
def node := nodeWith false

/-- A replay can free temporary objects. Their addresses remain absent.
Ordinary argument graphs must still allocate every slot. -/
def slot (extended : Bool) (i : Nat) : Option HeapObject → Bool
  | none => extended
  | some o => nodeWith extended i o

/-- Check the entire prefix without renumbering shared references. -/
def checkWith (extended : Bool) (s : State) : Bool :=
  (List.range s.next).all fun i => slot extended i (s.heap i)

/-- The root of a published value must still be live. A dense argument
graph supplies this information at every address below its frontier. -/
def rooted (extended : Bool) (s : State) (i : Nat) : Bool :=
  if extended then checkWith true s && (s.heap i).isSome else checkWith false s

/-- Checking a live root checks all earlier allocations as well. -/
theorem checked {s : State} {i : Nat} {extended : Bool} (ok : rooted extended s i = true) :
    checkWith extended s = true := by
  cases extended <;> simp [rooted] at ok <;> first | exact ok | exact ok.1

/-- Check an ordinary argument graph. -/
def check := checkWith false

variable {extended : Bool} {P : State → Prop}

/-- Setting the count of a newly allocated object to zero gives exactly the
persistent object, without renumbering it or its fields. -/
private theorem uncount {s : State} {o : HeapObject} (build : GraphBuilder extended P)
    (graph : P (s.allocate o).1)
    (count : o.header.references = .singleThreaded 1) :
    P (s.allocate (o.withReferences .uncounted)).1 := by
  have found : (s.allocate o).1.heap s.next = some o :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  have eq := build.count graph found count 0 (by decide)
  have same : ((s.allocate o).1.replaceObject s.next (o.withReferences .uncounted)) =
      (s.allocate (o.withReferences .uncounted)).1 := by
    simp only [State.replaceObject, State.allocate]
    congr 1
    funext i
    by_cases h : i = s.next <;> simp [CertiLean.Runtime.Heap.insert, h]
  rw [← same]
  exact eq

/-- Allocate the object exactly as it occurs in the source heap. -/
private theorem extend {s : State} {o : HeapObject} (build : GraphBuilder extended P)
    (prev : P s) (valid : nodeWith extended s.next o = true) : P (s.allocate o).1 := by
  obtain ⟨⟨rc, tag, other⟩, payload⟩ := o
  cases rc <;> try contradiction
  cases payload <;> simp only [nodeWith, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.false_eq_true] at valid <;> try contradiction
  case constructor vs us bs =>
    obtain ⟨⟨⟨⟨rfl, maxTag⟩, arity⟩, space⟩, ok⟩ := valid
    exact uncount build (build.ctor (info := ctor tag vs us bs) (words := us) (bytes := bs)
      prev ⟨maxTag, arity, space⟩ (fields ok) rfl rfl rfl) rfl
  case array sz cap vs =>
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, fit⟩, room⟩, ok⟩ := valid
    exact uncount build (build.array (cap := cap) prev fit room (fields ok)) rfl
  case scalarArray w sz cap bytes =>
    obtain ⟨⟨⟨⟨⟨⟨enabled, rfl⟩, rfl⟩, small⟩, length⟩, room⟩, fit⟩ := valid
    exact uncount build (build.scalarArray enabled prev small length room fit) rfl
  case string sz cap len bytes =>
    split at valid
    · contradiction
    next text found =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, room⟩, allowed⟩, rfl⟩, fit⟩ := valid
      rw [Text.of_ofBytes? found, ← text.size_eq, ← text.length_eq]
      refine uncount build (build.string prev text.string cap ?_ fit ?_) rfl
      · rwa [text.size_eq]
      · intro ordinary
        simpa [ordinary, text.size_eq] using allowed

/-- The allocated prefix, independent of the initializer's stack frame. -/
def first (s : State) (n : Nat) : State :=
  ⟨State.empty.locals, fun i => if i < n then s.heap i else none, n⟩

/-- Allocate every checked object in source address order. -/
theorem construct {s : State} (build : GraphBuilder extended P) (ok : checkWith extended s = true)
    (n : Nat) (bound : n ≤ s.next) : P (first s n) := by
  induction n with
  | zero =>
    have eq : first s 0 = State.empty := by simp [first, State.empty]; rfl
    rw [eq]
    exact build.empty
  | succ n ih =>
    have valid := List.all_eq_true.mp ok n (List.mem_range.mpr bound)
    have eq : first s (n + 1) = (match s.heap n with
        | none => { first s n with next := n + 1 }
        | some o => ((first s n).allocate o).1) := by
      cases found : s.heap n <;> simp only [first, State.allocate] <;>
        congr 1 <;> funext i <;> by_cases h : i = n
      all_goals
        first
        | subst i; simp [found]
        | have bound' : i < n + 1 ↔ i < n :=
            ⟨fun le => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ le) h, Nat.lt_succ_of_lt⟩
          simp only [CertiLean.Runtime.Heap.insert, ite_eq_right h, bound']
    rw [eq]
    have prev := ih (Nat.le_of_succ_le bound)
    cases found : s.heap n <;> rw [found] at valid
    · exact build.skip valid prev
    · exact extend build prev valid

private theorem ordinary (pointers : Name → Concrete.Value) :
    GraphBuilder false (ArgumentGraph pointers) where
  empty := .empty
  skip := nofun
  array := .array
  scalarArray := nofun
  string := by
    intro s prev text cap _ fits literal
    cases literal rfl
    exact .string prev text fits
  ctor := .ctor
  count := .count

/-- An ordinary checked object extends the argument graph. -/
theorem step {s : State} {pointers} {o : HeapObject} (prev : ArgumentGraph pointers s)
    (valid : node s.next o = true) : ArgumentGraph pointers (s.allocate o).1 :=
  extend (ordinary pointers) prev valid

/-- Every ordinary checked prefix is an argument graph. -/
theorem built {s : State} (ok : check s = true) (pointers : Name → Concrete.Value)
    (n : Nat) (bound : n ≤ s.next) : ArgumentGraph pointers (first s n) :=
  construct (ordinary pointers) ok n bound

end Graph

end CertiLean.EndToEnd.Cached
