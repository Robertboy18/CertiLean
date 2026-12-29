/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.Tactic.Certify.Route.ScalarPath
import all CertiLean.EndToEnd.Closing.InitialLayoutReached

/-! # Simultaneous placement of observed boolean fields

The two operands of a short-circuiting computation can share a parent,
a whole chain of parents or just the root. Place each observed object
once and prove that every selected byte of every object is readable.
Unobserved bytes and fields are unrestricted in actual calls.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Flags
open Lean Compiler.LCNF
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC EntryPointClight
open CertiLean.Runtime (State Heap)
open Field
open Closing Closing.Input
open CertiLean.Simulation.Concrete.Heap

/-- Complete states constructed by installing the selected objects. -/
abbrev World (p : CheckedProgram) (reserved : Block → Prop) :=
  CompleteFrom p.composites (StaticStart p reserved) (fun _ => .undefined) reserved

/-- A memory extension preserves old heap observations and block identities. -/
structure Extension (a : BlockAllocation) (s : State) (a' : BlockAllocation) (s' : State) :
    Prop where
  world : a.Extends a'
  heap : ∀ x o, s.heap x = some o → s'.heap x = some o

/-- A represented object can be installed in any complete world, and
installing later siblings keeps its observations valid. -/
structure Object where
  holds : Heap → SourceValue → Prop
  keep : ∀ {h h' x}, holds h x → (∀ a o, h a = some o → h' a = some o) → holds h' x
  place : ∀ {p : CheckedProgram} {reserved a s m}, World p reserved a s m →
    ∃ a' s' m' x, World p reserved a' s' m' ∧ Extension a s a' s' ∧
      x.IsObject ∧ (∃ target, a'.ValueRelation x target) ∧ holds s'.heap x

/-- No condition on an unobserved field. The witness uses a tagged zero. -/
def any : Object where
  holds _ _ := True
  keep ok _ := ok
  place := by
    intro p reserved a s m world
    exact ⟨a, s, m, .tagged 0, world, ⟨.refl _, fun _ _ h => h⟩,
      (zero a).1, (zero a).2, trivial⟩

/-- Each selected child is readable at its actual object slot. -/
def Children (heap : Heap) (objects : List Object) (fields : List SourceValue) : Prop :=
  ∀ (i : Nat) (child : Object), objects[i]? = some child →
    ∃ value, fields[i]? = some value ∧ child.holds heap value

private theorem install {p : CheckedProgram} {reserved a s m}
    (before : World p reserved a s m) (objects : List Object) :
    ∃ a' s' m' fields, World p reserved a' s' m' ∧ Extension a s a' s' ∧
      List.length fields = objects.length ∧
      (∀ v ∈ fields, v.IsObject ∧ ∃ target, a'.ValueRelation v target) ∧
      Children s'.heap objects fields := by
  induction objects generalizing a s m with
  | nil =>
    exact ⟨a, s, m, [], before, ⟨.refl _, fun _ _ h => h⟩, rfl, by simp, by simp [Children]⟩
  | cons head tail ih =>
    obtain ⟨b, t, n, x, placed, first, object, ⟨v, rel⟩, seen⟩ := head.place before
    obtain ⟨c, u, k, xs, final, later, len, related, reads⟩ := ih placed
    refine ⟨c, u, k, x :: xs, final, ⟨first.world.trans later.world,
      fun y o got => later.heap y o (first.heap y o got)⟩, congrArg Nat.succ len, ?_, ?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨object, v, BlockAllocation.ValueRelation.transport later.world rel⟩
      · exact related y h
    · intro i child get
      cases i with
      | zero =>
        cases Option.some.inj get
        exact ⟨_, rfl, head.keep seen later.heap⟩
      | succ j => exact reads j child get

/-- The compiler's object and scalar counts bound every observation. -/
structure Node where
  info : CtorInfo
  children : List Object
  flags : List (Option Bool)
  ready : CtorReady RuntimeLimits.lean64 info
  arity : children.length = info.size
  count : flags.length = info.ssize

/-- Only the bytes assigned to actual source fields are constrained. -/
def Node.reads (n : Node) (heap : Heap) (v : SourceValue) : Prop :=
  ∃ a obj fields words data, v = .heap a ∧ heap a = some obj ∧
    obj.payload = .constructor fields words data ∧
    n.info.size + n.info.usize = fields.length + words.length ∧
    Children heap n.children fields ∧
    ∀ (i : Nat) (b : Bool), n.flags[i]? = some (some b) → data[i]? = some b.toUInt8

private theorem Node.keep {n : Node} {h h' x} (read : n.reads h x)
    (same : ∀ a o, h a = some o → h' a = some o) : n.reads h' x := by
  obtain ⟨a, o, fs, ws, bs, eq, get, body, sizes, children, bytes⟩ := read
  refine ⟨a, o, fs, ws, bs, eq, same a o get, body, sizes, ?_, bytes⟩
  intro i child found
  obtain ⟨v, field, ok⟩ := children i child found
  exact ⟨v, field, child.keep ok same⟩

/-- First install the children, then construct a single object with all
its selected bytes initialized. A constructor need not be duplicated
when two reads follow the same projection. -/
def Node.object (n : Node) : Object where
  holds := n.reads
  keep := by exact Node.keep
  place := by
    intro p reserved a s m before
    obtain ⟨b, t, k, fields, placed, ext, len, related, children⟩ := install before n.children
    let data := n.flags.map fun flag => (flag.getD false).toUInt8
    let obj := constructorWith n.info fields (List.replicate n.info.usize 0) data
    have enough : data.length = n.info.ssize := by simp [data, n.count]
    obtain ⟨memory, done⟩ := put placed n.ready (len.trans n.arity) related enough
    have rel := ((placed.reachedFrom (StaticStart.ready dispatcherIds)).ready
      (StaticStart.ready dispatcherIds)).1.1
    have same : ∀ a o, t.heap a = some o → (t.allocate obj).1.heap a = some o := by
      intro address o hit
      rw [State.allocate_preserves_lookup _ _ _
        (Nat.ne_of_lt (rel.sourceWellFormed.heapBelowNext _ _ hit))]
      exact hit
    refine ⟨_, _, memory, .heap t.next, done, ⟨ext.world.trans b.extend_extends,
      fun y o got => same _ _ (ext.heap y o got)⟩, trivial, fresh placed,
      t.next, obj, fields, List.replicate n.info.usize 0, data, rfl,
      State.allocate_lookup .., rfl, ?_, ?_, ?_⟩
    · simp [len, n.arity]
    · intro i child slot
      obtain ⟨v, found, ok⟩ := children i child slot
      exact ⟨v, found, child.keep ok same⟩
    · intro i bit slot
      simp [data, List.getElem?_map, slot]

end CertiLean.EndToEnd.Flags
