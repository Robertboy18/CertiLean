/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOCall
public import CertiLean.Tactic.Certify.LiveRoot.Runs

/-! # Moving a published reference into a linked reader

The two files have independently constructed global environments and
allocations. Rebuild the exact constructor and its reference after the
reader's own statics. Addresses are local to each file. The constructor
tag and every immediate field come from the supplier.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (CellKind)

/-- Two immutable startup headers and the exact fields in the reader's
address space, with the constructor allocated before the reference. -/
def rebuilt (s : CertiLean.Runtime.State) (tag : Nat) (xs : List Nat) :=
  let fields := record tag xs
  let first := (s.allocate fields).1.replaceObject s.next (fields.withReferences .uncounted)
  let object := CellKind.ref.object (.heap s.next)
  (first.allocate object).1.replaceObject first.next (object.withReferences .uncounted)

variable {s : CertiLean.Runtime.State} {tag : Nat} {xs : List Nat}
  {codes : Name → Value} {r a b : SourceAddress}

/-- Any represented flat record can be reconstructed from the reader's
initial heap. Both nodes become persistent before the reader runs. -/
theorem rebuild (valid : (record tag xs).Valid RuntimeLimits.lean64)
    (small : ∀ i ∈ xs, i < 2 ^ 63) :
    LiveRoot.Graph codes s (rebuilt s tag xs) ∧
      (rebuilt s tag xs).Persistent (.heap (s.next + 1)) := by
  let info : CtorInfo := ⟨.anonymous, tag, xs.length, 0, 0⟩
  have made : HeapGraph codes s (s.allocate (record tag xs)).1 := by
    refine HeapGraph.ctor (info := info) (fields := xs.map CertiLean.Runtime.Value.tagged)
      (words := []) (bytes := []) .empty ?_ (List.length_map _) ?_ rfl rfl
    · exact ⟨valid.2.1, by simpa [info] using valid.2.2.2.1, valid.2.2.2.2.1⟩
    · intro v member
      obtain ⟨i, inside, rfl⟩ := List.mem_map.mp member
      exact .small (small _ inside)
  have child := LiveRoot.Graph.uncounted (.more .empty made.extended)
    (s.allocate_lookup _) (count := 1) rfl
  exact child.uncountedRef (v := .heap s.next) (.pointer (CertiLean.Runtime.Heap.insert_self ..))

/-- Every represented tagged field is small enough for the reader
graph, irrespective of which foreign answer produced it. -/
private theorem fieldBound {ids : ProjectionHeaderClight.Identifiers} {reserve : Block → Prop}
    {w : BlockAllocation} {m : Memory.State} (found : s.heap b =
      some ((record tag xs).withReferences .uncounted))
    (relation : AllocationStateRelation ids reserve w s m) : ∀ i ∈ xs, i < 2 ^ 63 := by
  have layout := (relation.constructors b _ (xs.map CertiLean.Runtime.Value.tagged)
    [] [] found rfl).layout
  intro i member
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp
    (List.mem_map_of_mem (f := CertiLean.Runtime.Value.tagged) member)
  obtain ⟨_, related, _⟩ := layout.objectFieldRead j _ found
  cases related with
  | tagged _ bound => exact bound

/-- One particular persistent reference has been installed in the
reader's linked memory, alongside all the reader's own statics. -/
def Prepared (codes : Name → Value) (reader : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (after : AfterCells)
    (tag : Nat) (xs : List Nat) : Prop :=
  let p := reader.program.input
  let items := reader.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  ∃ orig first slot linked,
    Global.initialMemory p = some orig ∧
    StaticWorld p items codes plan first orig ∧
    LiveRoot.Backed p (LiveRoot.entry key).2 slot orig linked ∧
    statics.Placed p (statics.PointerBlock p) first linked ∧
    ∀ digits, LiveRoot.Installed codes p statics key first slot linked after digits
      (rebuilt plan.state tag xs) (plan.state.next + 1)

/-- Rebuild the exact installed fields after any reader startup.
The concrete layout supplies validity and the bounds on the fields. -/
theorem Installed.graph {program : CheckedProgram} {symbol : String}
    {need : RouteNeeds} {supplierCodes : Name → Value} {reserve : Block → Prop}
    {w : BlockAllocation} {m : Memory.State} (fromState : CertiLean.Runtime.State)
    (installed : Installed program symbol need supplierCodes r a b tag xs reserve w s m)
    (shape : Returned s r a b tag xs) :
    LiveRoot.Graph codes fromState (rebuilt fromState tag xs) ∧
      (rebuilt fromState tag xs).Persistent (.heap (fromState.next + 1)) := by
  obtain ⟨_, _, _, _, held, _⟩ := installed
  have diff : b ≠ r := (Nat.ne_of_lt shape.older).symm
  have child : ((marked s a b tag xs).eraseObject r).heap b =
      some ((record tag xs).withReferences .uncounted) := by
    simp [marked, CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase,
      CertiLean.Runtime.State.replaceObject, diff]
  have valid : (record tag xs).Valid RuntimeLimits.lean64 :=
    ⟨by exact Nat.zero_lt_one, (held.relation.sourceWellFormed.validObjects _ _ child).2⟩
  exact rebuild valid (fieldBound child held.relation)

/-- Use the address-independent contents of a successful supplier in
every reader proved for the exact registered key. This connects two
checked files and does not identify their separate block maps. -/
theorem Installed.reader {supplier reader : Closing.Input} {key : Name × String}
    {need : RouteNeeds} {supplierCodes : Name → Value} {reserve : Block → Prop}
    {w : BlockAllocation} {m : Memory.State} {plan : StaticPlan} {names : List (Name × String)}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {access : Bool} {after : AfterCells}
    (installed : Installed supplier.program key.2 need supplierCodes r a b tag xs reserve w s m)
    (known : Registered supplier key.1 key.2)
    (shape : Returned s r a b tag xs)
    (read : LiveRoot.Runs codes reader plan names key members pointers access after) :
    Registered supplier key.1 key.2 ∧ Prepared codes reader plan names key after tag xs := by
  obtain ⟨_, _, _, orig, first, slot, linked, init, world, backed, placed, supply⟩ := read
  obtain ⟨graph, persistent⟩ := installed.graph (codes := codes) plan.state shape
  exact ⟨known, orig, first, slot, linked, init, world, backed, placed,
    fun digits => (supply digits _ graph).1 _ persistent⟩

end CertiLean.EndToEnd.IOPublication
