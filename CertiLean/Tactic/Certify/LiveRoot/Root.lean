/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Link
public import CertiLean.Tactic.Certify.Publication.IOSlot

/-! # The storage of a global reference in a reader

An external declaration gets its storage from the checked in-place link.
A non-extern definition has its own writable word in the initial memory.
The checks distinguish those cases before the first store.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- Two ways a reader can obtain its pointer slot. -/
inductive Origin where
  | imported
  | defined

/-- Require the matching storage class in the reader's actual program. -/
noncomputable def Origin.check (origin : Origin) (input : Closing.Input) (key : Name × String) :
    Bool :=
  match origin with
  | .imported => declarationCheck input.program.input (LP64ClightContext.sourceIdentifier key.2)
  | .defined => IOPublication.pointerCheck input key.2

/-- A definition uses the original memory as is. Only an import permits
the second memory to differ from the reader's initial memory. -/
def Origin.Storage (origin : Origin) (input : Closing.Input) (key : Name × String)
    (slot : Block) (orig linked : Memory.State) : Prop :=
  let id := LP64ClightContext.sourceIdentifier key.2
  match origin with
  | .imported => Backed input.program.input id slot orig linked
  | .defined =>
    (Global.ofProgram input.program.input).findSymbol id = some slot ∧
    orig.validAccess .int64 slot 0 .writable = true ∧ linked = orig

variable {origin : Origin} {input : Closing.Input} {key : Name × String} {slot : Block}
  {orig linked : Memory.State}

/-- Both storage proofs fix the address of the same emitted symbol. -/
theorem Origin.Storage.symbol (storage : origin.Storage input key slot orig linked) :
    (Global.ofProgram input.program.input).findSymbol
      (LP64ClightContext.sourceIdentifier key.2) = some slot := by
  cases origin
  · exact Backed.symbol storage
  · exact storage.1

/-- Both cases supply permission to store the root pointer. -/
theorem Origin.Storage.writable (storage : origin.Storage input key slot orig linked) :
    linked.validAccess .int64 slot 0 .writable = true := by
  cases origin
  · exact Backed.writable storage
  · exact storage.2.2.symm ▸ storage.2.1

/-- Reserve the slot before executing any of the reader's initializers.
External slots initially have no count word. Owned slots are writable
and hence distinct from all read-only static objects. -/
theorem Origin.reserve {plan : StaticPlan} {codes : Name → Value}
    {reserve : Block → Prop} {first : BlockAllocation}
    (check : origin.check input key = true)
    (start : plan.Start input.program.input input.programCertificate.surfaceUnit.items
      codes reserve first plan.state orig) :
    ∃ slot linked, origin.Storage input key slot orig linked ∧
      plan.Start input.program.input input.programCertificate.surfaceUnit.items
        codes (fun b => reserve b ∨ b = slot) first plan.state orig := by
  cases origin
  · obtain ⟨slot, linked, link⟩ := back input.programCertificate.definitionNamesNodup
      (id := LP64ClightContext.sourceIdentifier key.2) check start.1
    refine ⟨slot, linked, link, start.1, start.2.1, ?_, rfl⟩
    rintro b (inside | rfl)
    · exact start.2.2.1 b inside
    · refine ⟨link.valid, fun a below eq => ?_⟩
      have load := start.2.1.counts a below
      rw [eq, link.noCount] at load
      contradiction
  · obtain ⟨slot, sym, access, held⟩ := IOPublication.protect
      (input := input) (symbol := key.2) check start
    exact ⟨slot, orig, ⟨sym, access, rfl⟩, held⟩

end CertiLean.EndToEnd.LiveRoot
