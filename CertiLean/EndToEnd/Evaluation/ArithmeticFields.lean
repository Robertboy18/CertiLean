/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumberReads
public import CertiLean.EndToEnd.Evaluation.LiteralResults

/-!
# Natural fields and an optional second parameter

Each field is read from the same constructor. Their slot numbers must
be distinct so that all source values are representable simultaneously.
The numbers may alias, including with the optional second argument.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Fields

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)
open DirectCall (Slots)

local notation "getter" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- Each field carries its source value and the corresponding getter. -/
structure Values where
  fields : List (Slot × Nat)
  other : Nat

/-- Read the inputs as natural numbers. -/
def Values.reads (v : Values) : List NumberSlots.Field :=
  v.fields.map fun (s, n) => ⟨s, .natural, n⟩

/-- Local names and their meanings after the projection sequence. -/
def Values.words (v : Values) (other : Option Clight.Ident) : List (Clight.Ident × Nat) :=
  (v.fields.map fun (s, n) => (s.dst, n)) ++ other.toList.map fun n => (n, v.other)

/-- A second formal argument is needed exactly when its name is given. -/
abbrev count (other : Option Clight.Ident) := other.toList.length + 1

/-- The selected constructor and the other argument, if present. -/
def Values.Holds (v : Values) (d : DigitTable) (other : Option Clight.Ident)
    (m : Memory.State) (vs : List Value) : Prop :=
  ∃ b x, vs = .pointer b .zero :: other.toList.map (fun _ => x) ∧
    NumberSlots.PlacedWith d.ghost v.reads m b ∧
    (other.isSome = true → Numbers.Reads Numbers.nat d.ghost m x v.other)

/-- A joint realization for an arbitrary digit table, even when all the
numbers are larger than the largest immediate. -/
noncomputable def inputs (p : CheckedProgram) (d : DigitTable) (other : Option Clight.Ident)
    (s : Slots (count other)) (v : Values) (distinct : (v.reads.map (·.slot.field)).Nodup) :
    Inputs Unit (ClightCall p (chosenBase p d.ghost)) :=
  s.inputs p _ (v.Holds d other) (by
    obtain ⟨m, x, _, live, read⟩ :=
      Numbers.nat.build ((OwnedNumber.reader d).ready Memory.empty) v.other
    obtain ⟨t, b, ext, fields⟩ := NumberSlots.placeWith (OwnedNumber.reader d) m distinct
    refine ⟨t, _, ?_, b, x, rfl, fields, fun _ => ?_⟩
    · simp [count]
    · exact Numbers.Reads.preserved ⟨read, live⟩ d.ghost_framed ext)

/-- Every listed word is in a live local and its representation is in
the original memory. This suffices even when a later call frees a result. -/
def Available (p : CheckedProgram) (d : DigitTable)
    (locals : LocalEnvironment (clightModel p (chosenBase p d.ghost)))
    (m current : Memory.State) (words : List (Clight.Ident × Nat)) : Prop :=
  ∀ {x n}, (x, n) ∈ words → ∃ v, Reads p (chosenBase p d.ghost) locals current x v ∧
    Numbers.Reads Numbers.nat d.ghost m v n

variable {p : CheckedProgram} {d : DigitTable}
  {locals : LocalEnvironment (clightModel p (chosenBase p d.ghost))}
  {temps : TempEnvironment (clightModel p (chosenBase p d.ghost))}
  {fn : Clight.Function} {xs : List Value} {m initial : Memory.State}
  {other : Option Clight.Ident} {arg : Keep.Layout} {v : Values}

/-- Reading the constructor parameter as well as the optional parameter. -/
private theorem initialReads {b : Block} {u : Value}
    (entry : Laws.Clight1FunctionEntry p (chosenBase p d.ghost) fn xs m locals temps initial)
    (passed : DirectCall.Passes p (chosenBase p d.ghost) fn.parameters xs
      (arg.argument :: other.toList) (.pointer b .zero :: other.toList.map (fun _ => u)))
    (num : other.isSome = true → Numbers.Reads Numbers.nat d.ghost m u v.other) :
    Reads p (chosenBase p d.ghost) locals initial arg.argument (.pointer b .zero) ∧
      Available p d locals m initial (other.toList.map fun x => (x, v.other)) := by
  cases passed with | cons parent rest =>
  refine ⟨initialRead entry parent (fun _ => rfl), ?_⟩
  cases other with
  | none => exact fun h => nomatch h
  | some x =>
    cases rest with | cons param _ =>
    intro y n mem
    have eq : (y, n) = (x, v.other) := List.mem_singleton.mp mem
    cases eq
    have cast := NumericField.canonicalWith (k := .natural) (num rfl)
    exact ⟨_, initialRead entry param cast.cast_eq, num rfl⟩

/-- No field assignment can overwrite the optional argument. -/
def Outside (other : Option Clight.Ident) (slots : List Slot) : Prop :=
  match other with
  | none => True
  | some x => x ∉ slots.map Slot.dst

/-- Execute the getters from the function entry. Positions and local
names have been checked against the actual signature. -/
theorem project {i : Closing.Input} {vs : List Value} {rest : Clight.Statement}
    {locals : LocalEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
    {ts : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
    (inline : i.inlineClosure = true)
    (absent : getter ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (ok : NumberSlots.Valid i.function arg (v.reads.map NumberSlots.Field.slot))
    (outside : Outside other (v.reads.map NumberSlots.Field.slot))
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program d.ghost)
      i.function xs m locals ts initial)
    (passed : DirectCall.Passes i.program (chosenBase i.program d.ghost) i.function.parameters xs
      (arg.argument :: other.toList) vs)
    (data : v.Holds d other m vs) :
    let rt := chosenBase i.program d.ghost
    ∃ t latest, initial.nextBlock.toNat ≤ t.nextBlock.toNat ∧
      Memory.ActiveLocals i.program rt locals m t ∧
      Available i.program d locals m t (v.words other) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (NumberSlots.setup arg rest (v.reads.map NumberSlots.Field.slot))
          .stop locals ts initial) tr
        (.executing i.function rest .stop locals latest t) := by
  obtain ⟨b, u, rfl, fields, num⟩ := data
  obtain ⟨parent, param⟩ := initialReads (arg := arg) (v := v) entry passed num
  obtain ⟨t, latest, next, frame, loaded, keep, tr, steps⟩ :=
    NumberSlots.prepareFrom (rest := rest) inline absent ok fields entry
      (Memory.ActiveLocals.ofEntry entry) parent ts
  refine ⟨t, latest, next, frame, ?_, tr, steps⟩
  intro x n mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨⟨s, a⟩, field, eq⟩ := List.mem_map.mp h
    change (s.dst, a) = (x, n) at eq
    cases eq
    exact loaded ⟨s, .natural, n⟩ (List.mem_map_of_mem field)
  · obtain ⟨y, right, read⟩ := param h
    refine ⟨y, keep ?_ right, read⟩
    obtain ⟨z, named, eq⟩ := List.mem_map.mp h
    change (z, v.other) = (x, n) at eq
    cases eq
    cases other with
    | none => contradiction
    | some w =>
      have same : x = w := List.mem_singleton.mp named
      exact same.symm ▸ outside

end CertiLean.EmitC.ArithmeticChain.Fields
