/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushMemory
public import CertiLean.Program.Ground.Represents

/-!
# Reading an empty array through a ground pointer

The program certificate supplies both loads. The pointer refers to the array's own backing
object and its header must decode to a zero count with the array tag. No write permission is
required on either block.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Check the zero-count header and the empty representation at the backing symbol. -/
def emptyObject (items : List Surface.ExternalItem) (target : String) : Bool :=
  match ToClight.findGlobalDefinition? items target with
  | none => false
  | some obj =>
    match obj.type, obj.initializer with
    | .named "lean_array_object", some init =>
      match ToClight.GroundObject.ofInitializer? ToClight.objectSizeOf "lean_array_object" init with
      | some (.array h 0 0 []) =>
        h.referenceCount == 0 &&
          UInt32.ofNat h.carrier == setHeaderTagOther (UInt32.ofNat h.compactSize)
            LeanHeader.constants.arrayTag 0
      | _ => false
    | _, _ => false

/-- Follow the address initializer to an empty array with zero capacity. -/
def emptyPointer (items : List Surface.ExternalItem) (name : String) : Bool :=
  match ToClight.findGlobalDefinition? items name with
  | some pointer =>
    match pointer.type, pointer.initializer with
    | .pointer _, some (.expression value) =>
      match ToClight.constantWord ToClight.objectSizeOf value with
      | some (.address target) => emptyObject items target
      | _ => false
    | _, _ => false
  | _ => false

variable {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (cert : Program.Certificate moduleName declarationNames output
      resolved runtime LP64ClightContext.context header main) {m : Memory.State}

/-- Check the backing global's actual initializers. -/
theorem emptyObject_readable (initialized : Global.initialMemory cert.program = some m)
    {target : String} (ok : emptyObject cert.surfaceUnit.items target = true) :
    ∃ b, (Global.ofProgram cert.program).findSymbol (LP64ClightContext.sourceIdentifier target) =
      some b ∧ Readable m b 0 [] := by
  unfold emptyObject at ok
  simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at ok
  split at ok
  · contradiction
  rename_i obj found
  obtain ⟨member, rfl⟩ := ToClight.findGlobalDefinition?_eq_some found
  split at ok
  · rename_i init typed initializer
    split at ok
    · rename_i h read
      obtain ⟨id, b, name, symbol, valid, count, header, size, cap, _⟩ :=
        cert.groundArrayObject_readback initialized member typed initializer read
      cases name
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      rw [ok.1] at count
      rw [ok.2] at header
      exact ⟨b, symbol, valid, count, ⟨⟨_, header⟩, size, cap, Nat.le_refl _, by decide⟩,
        fun i hi => absurd hi (Nat.not_lt_zero _), fun _ h => nomatch h⟩
    · contradiction
  · contradiction

/-- Tie the initial array to the very pointer load supplied by a static placement. -/
theorem emptyPointer_readable (initialized : Global.initialMemory cert.program = some m)
    {name : String} (ok : emptyPointer cert.surfaceUnit.items name = true)
    {p b : Block} (symbol : (Global.ofProgram cert.program).findSymbol
      (LP64ClightContext.sourceIdentifier name) = some p)
    (load : m.load .int64 p 0 = some (.pointer b Offset.zero)) :
    Readable m b 0 [] := by
  unfold emptyPointer at ok
  simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at ok
  split at ok
  · rename_i pointer found
    obtain ⟨member, rfl⟩ := ToClight.findGlobalDefinition?_eq_some found
    split at ok
    · rename_i pointee value typed initializer
      split at ok
      · rename_i target word
        obtain ⟨_, _, _, id, hs, _, ht, value⟩ :=
          cert.addressGlobal_load initialized member typed initializer word
        cases id
        obtain ⟨_, same, h⟩ := emptyObject_readable cert initialized ok
        rw [symbol] at hs
        cases hs
        rw [ht] at same
        cases same
        rw [load] at value
        cases value
        exact h
      · contradiction
    · contradiction
  · contradiction

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
