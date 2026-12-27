module

public import CertiLean.EndToEnd.Claim.ScalarCall
public import CertiLean.Source.Claim.AllTables

import all Init.Data.Repr

/-! # Exported scalar calls and boxed results in initializer replay -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source CertiLean.EmitC

/-- Print the word directly when it fits both supported platforms. This keeps
kernel reduction independent of the opaque platform width on that range. -/
def wordText (w : UInt64) : String :=
  if w.toNat < 2 ^ 32 then String.ofList (Nat.toDigits 10 w.toNat)
  else USize.repr w.toUSize

/-- The short path drops a modulus only after proving that it leaves the word unchanged. -/
theorem wordText_eq (w : UInt64) : wordText w = USize.repr w.toUSize := by
  unfold wordText
  split
  · rename_i small
    have bound : w.toNat < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le small USize.le_size
    rw [USize.repr, UInt64.toNat_toUSize, Nat.mod_eq_of_lt bound]
  · rfl

/-- The decimal conversion allocates a fresh string and leaves its scalar argument alone. -/
def decimalCall (c : Scalar) (s : State) : Option (State × Value) := do
  let .usize w := c | none
  let text := wordText w
  letI : Decidable (Model.FreshBytesOp.Step.stringBound text) := by
    unfold Model.FreshBytesOp.Step.stringBound
    infer_instance
  if Model.FreshBytesOp.Step.stringBound text then some (s.allocate (.initialString text))
  else none

/-- The string size and the value returned by allocation establish the runtime table entry. -/
theorem decimalCall_sound {gives : Model.ForeignAnswers} {p : Primitives} {c : Scalar}
    {s t : State} {v : Value}
    (h : decimalCall c s = some (t, v)) : (p.withTables gives).call ``USize.repr [.scalar c] s t v := by
  cases c <;> try contradiction
  rename_i w
  simp only [decimalCall] at h
  split at h <;> try contradiction
  rename_i fits
  cases h
  refine .inr ⟨.fixed .freshBytes, Model.FreshBytesOp.decimal, rfl, .scalar (.usize w), [],
    wordText w, s, rfl, rfl, ?_, fits, rfl, rfl, rfl⟩
  exact ⟨w, rfl, wordText_eq w⟩

/-- Evaluate the row of a scalar export on its actual argument. -/
def scalarCall (f : Name) (c : Scalar) (s : State) : Option (State × Value) := do
  if f = ``USize.repr then return ← decimalCall c s
  let op ← Model.ScalarOp.all.find? (·.name == f)
  return (s, ← op.row.call [.scalar c])

/-- A successful row lookup witnesses a step of the exported scalar table. -/
theorem scalarCall_sound {gives : Model.ForeignAnswers} {p : Primitives} {f : Name} {c : Scalar}
    {s t : State} {v : Value}
    (h : scalarCall f c s = some (t, v)) : (p.withTables gives).call f [.scalar c] s t v := by
  simp only [scalarCall] at h
  split at h
  · subst f
    exact decimalCall_sound h
  obtain ⟨op, found, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, row, answer⟩ := Option.bind_eq_some_iff.mp step
  cases answer
  have named := List.find?_some found
  exact .inr ⟨.fixed .scalars, op, beq_iff_eq.mp named, rfl, row⟩

/-- Mix two hashes of one width, as the inline function of `lean.h` for this width does. -/
def mixCall (f : Name) (a b : Scalar) (s : State) : Option (State × Value) :=
  match a, b with
  | .uint64 a, .uint64 b =>
    if f = ``mixHash then some (s, .scalar (.uint64 (ToClight.mixHash64 a b))) else none
  | .uint32 a, .uint32 b =>
    if f = ``mixHash32 then some (s, .scalar (.uint32 (ToClight.mixHash32 a b))) else none
  | _, _ => none

/-- Both widths are entries of the table of number calls. -/
theorem mixCall_sound {gives : Model.ForeignAnswers} {p : Primitives} {f : Name} {a b : Scalar}
    {s t : State} {v : Value} (h : mixCall f a b s = some (t, v)) :
    (p.withTables gives).call f [.scalar a, .scalar b] s t v := by
  unfold mixCall at h
  split at h
  · split at h <;> try contradiction
    subst f
    cases h
    exact .inr ⟨.fixed .numbers, Model.NumberOp.mixHash .w64, rfl, _, _, rfl, rfl, rfl⟩
  · split at h <;> try contradiction
    subst f
    cases h
    exact .inr ⟨.fixed .numbers, Model.NumberOp.mixHash .w32, rfl, _, _, rfl, rfl, rfl⟩
  · contradiction

/-- Allocate a scalar box when the type and the value agree. Small scalars use tags. -/
def box (ty : Expr) (v : Value) (s : State) : Option (State × Value) :=
  match Correspondence.SupportedType.ofExpr? ty, v with
  | some .float, .scalar (.floatBits w) =>
    some (s.allocate (.initialBoxedScalar .little (.floatBits w)))
  | some .float32, .scalar (.float32Bits w) =>
    some (s.allocate (.initialBoxedScalar .little (.float32Bits w)))
  | some .uint64, .scalar (.uint64 w) =>
    some (s.allocate (.initialBoxedScalar .little (.uint64 w)))
  | some .usize, .scalar (.usize w) =>
    some (s.allocate (.initialBoxedScalar .little (.usize w)))
  | _, _ => Claim.boxSmall? ty v s

/-- Heap boxes have exactly the bytes and address of the source allocation. -/
theorem box_sound {ty : Expr} {v r : Value} {s t : State} (h : box ty v s = some (t, r)) :
    BoxEvaluation .little ty v s t r := by
  rw [box.eq_def] at h
  generalize found : Correspondence.SupportedType.ofExpr? ty = kind at h
  split at h
  all_goals first
    | exact Claim.boxSmall?_sound h
    | obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found
      cases h
      constructor

end CertiLean.EndToEnd.CellReplay
