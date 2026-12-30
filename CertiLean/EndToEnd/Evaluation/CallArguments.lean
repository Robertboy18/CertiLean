/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.DirectCall

/-!
# Selecting parameters of a direct call

The operand positions need not be adjacent or in the order of the function's
parameters. All remaining arguments, including erased parameters, may vary.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd Source.Claim

/-- Extract a candidate with a caller-supplied interpretation of the
operands. The kernel checks the entire function against that candidate. -/
def inspectWith {α : Type} (fn : Clight.Function)
    (read : List Clight.Expr → Option (List Clight.Ident × α)) : Option (Layout × α) := do
  let [(dst, _)] := fn.variables | none
  let (tmp, _) :: _ := fn.temporaries | none
  let .label start (.sequence (.sequence (.sequence _
    (.call _ (.variable callee _) args)) _) _) := fn.body | none
  let (names, extra) ← read args
  return (⟨fn.parameters, names, callee, start, dst, tmp⟩, extra)

/-- The argument-free setup uses only named parameters and the result temporary. -/
def inspect (fn : Clight.Function) : Option Layout := do
  guard (fn.temporaries.length == 1)
  let (l, ()) ← inspectWith fn fun args => do
    let names ← args.mapM fun arg => do
      let .variable name _ := arg | none
      return name
    return (names, ())
  return l

/-- Exactly `n` different parameter positions, in the order passed to the callee. -/
structure Slots (n : Nat) where
  arity : Nat
  positions : List Nat
  count : positions.length = n
  distinct : positions.Nodup
  bounded : positions.all (· < arity) = true

variable {n : Nat}

/-- The selection has the arity, names, order and types of this wrapper. -/
def Slots.Matches (s : Slots n) (l : Layout) : Prop :=
  l.parameters.length = s.arity ∧
  s.positions.map (fun i => l.parameters[i]?) = l.operands.map (fun x => some (x, object))

/-- Projection from a complete argument list to the words supplied to the callee. -/
def Slots.Selects (s : Slots n) (xs vs : List Value) : Prop :=
  s.arity = xs.length ∧ s.positions.map (fun i => xs[i]?) = vs.map some

/-- Any words can be supplied simultaneously at the specified positions.
They need not be distinct, even when two words are heap pointers. -/
private theorem fill {arity : Nat} {positions : List Nat} {vs : List Value}
    (count : positions.length = vs.length) (distinct : positions.Nodup)
    (bounded : ∀ i ∈ positions, i < arity) :
    ∃ xs : List Value, arity = xs.length ∧
      positions.map (fun i => xs[i]?) = vs.map some := by
  induction positions generalizing vs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count.symm
    exact ⟨List.replicate arity (.long 1), (List.length_replicate ..).symm, rfl⟩
  | cons i is ih =>
    obtain _ | ⟨v, vs⟩ := vs
    · cases count
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨xs, len, placed⟩ := ih (Nat.succ.inj count) tail
      (fun j h => bounded j (List.mem_cons_of_mem i h))
    refine ⟨xs.set i v, by simpa using len, ?_⟩
    rw [List.map_cons, List.map_cons, List.getElem?_set_self (len ▸ bounded i List.mem_cons_self),
      ← placed]
    congr 1
    exact List.map_inj_left.mpr fun j h => by
      rw [List.getElem?_set, ite_eq_right (show i ≠ j from fun eq => absent (eq ▸ h))]

/-- Build an input relation from any representation covering the selected
values. No assumption on the unused words enters the relation. -/
def Slots.inputs (s : Slots n) (p : CheckedProgram) (rt : Interface)
    (rep : Memory.State → List Value → Prop)
    (covers : ∃ m vs, n = vs.length ∧ rep m vs) : Inputs Unit (ClightCall p rt) where
  Rep _ c := ∃ vs, s.Selects c.arguments vs ∧ rep c.memory vs
  covers _ := by
    obtain ⟨m, vs, len, holds⟩ := covers
    obtain ⟨xs, size, positions⟩ := fill (s.count.trans len) s.distinct
      (fun i h => of_decide_eq_true (List.all_eq_true.mp s.bounded i h))
    exact ⟨⟨xs, m, .stop⟩, vs, ⟨size, positions⟩, holds⟩

/-- The selected words occur at the declared object parameters of the
actual wrapper. This establishes the premises for reading its locals. -/
theorem Slots.passes {s : Slots n} {l : Layout} {xs vs}
    (matchesSlots : s.Matches l) (selection : s.Selects xs vs)
    (p : CheckedProgram) (rt : Interface) :
    Passes p rt l.parameters xs l.operands vs := by
  have left := matchesSlots.2
  have right := selection.2
  clear selection matchesSlots
  generalize l.operands = names at left ⊢
  generalize s.positions = ids at left right
  induction ids generalizing names vs with
  | nil =>
    simp only [List.map_nil, eq_comm (a := []), List.map_eq_nil_iff] at left right
    subst names vs
    exact .nil
  | cons i is ih =>
    obtain _ | ⟨x, names⟩ := names
    · cases left
    obtain _ | ⟨v, vs⟩ := vs
    · cases right
    simp only [List.map_cons, List.cons.injEq] at left right
    have member : ((x, object), v) ∈ l.parameters.zip xs := by
      obtain ⟨hx, ex⟩ := List.getElem?_eq_some_iff.mp left.1
      obtain ⟨hv, ev⟩ := List.getElem?_eq_some_iff.mp right.1
      exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by simp [ex, ev]⟩
    exact .cons (parameterValueMember_of_mem_zip (model := clightModel p rt) member)
      (ih names left.2 right.2)

/-- All checks on a direct call to a known callee. The closed list
contains the callee and any internal helper functions it can reach. -/
structure Checked (i : Closing.Input) (l : Layout) (s : Slots n)
    (callee : Clight.Fundef) (helpers : List Clight.Ident) : Prop where
  shape : l.Matches object i.function
  slots : s.Matches l
  defined : (l.callee, .function callee) ∈ i.program.input.definitions
  abi : fundefType callee = .function (signature l.operands) object Clight.defaultCallingConvention
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: helpers) = true


open RuntimeRefinement Tactic.Header.Inline

/-- Reading an injective projection determines the full result, including
dependent wrappers whose other fields are proofs. -/
def projected {A B : Type} (out : MemRep A) (view : B → A) (inj : Function.Injective view) :
    MemRep B where
  holds m b v := out.holds m (view b) v
  functional _ _ _ _ h h' := inj (out.functional _ _ _ _ h h')

/-- The callee may update a caller-owned block. The wrapper must be able
to read the result after assigning to its local and releasing the frame. -/
def Outcome {B : Type} (p : CheckedProgram) (callee : Clight.Fundef) (vs : List Value)
    (m body : Memory.State) (out : MemRep B) (result : B) : Prop :=
  let rt := chosenBase p MpzGhost.ofExtent
  ∃ exit v, body.PreservesBlocksOutside m.validBlock exit ∧
    CastedValue (clightModel p rt) object v ∧
    (∀ final, Leaves m body exit final → out.holds final result v) ∧
    Resume p rt callee vs body exit v

/-- Compose the call on the selected operands with the whole caller. -/
theorem Checked.returns {i : Closing.Input} {l : Layout} {s : Slots n}
    {callee : Clight.Fundef} {fs : List Clight.Ident} {m : Memory.State} {xs vs}
    {B : Type} (out : MemRep B) (result : B)
    (ok : Checked i l s callee fs) (select : s.Selects xs vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel i.program
      (chosenBase i.program MpzGhost.ofExtent)) object v)
    (run : ∀ body, m.PreservesExistingBlocks body →
      Outcome i.program callee vs m body out result) :
    Numbers.Returns i.program (chosenBase i.program MpzGhost.ofExtent) i.function xs m
      out result := by
  obtain ⟨final, v, _, read, tr, steps⟩ := DirectCall.executes
    (owned := m.validBlock) (out := fun m v => out.holds m result v)
    ok.shape (.pointer _ _) i.programCertificate.definitionNamesNodup ok.defined ok.abi
    (ok.slots.1.trans select.1) (Slots.passes ok.slots select _ _) casts
    (fun _ h => h) run
  exact ⟨v, final, tr, read, steps⟩

/-- A faithful view of the wrapper result can be read through the callee's
representation, even for dependent result types in higher universes. -/
theorem readResult {B : Sort _} {C : Sort _} {D : Sort _} {value : B} {result : C}
    {observe : B → D} {view : C → D} (inj : Function.Injective view)
    (source : observe value = view result) (holds : B → Prop)
    (unique : ∀ x y, holds x → holds y → x = y) (read : holds value) :
    ∀ b, (∃ v, holds v ∧ observe v = view b) ↔ b = result := by
  intro b
  constructor
  · rintro ⟨v, encoded, same⟩
    exact inj (same.symm.trans ((congrArg observe (unique v value encoded read)).trans source))
  · rintro rfl
    exact ⟨_, read, source⟩

end CertiLean.EmitC.DirectCall
