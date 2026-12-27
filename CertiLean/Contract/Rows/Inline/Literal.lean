/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.Claim

/-!
# Inline wrappers that read a C string literal

A literal is addressed by symbol. Its block depends on the surrounding
program. State the readback condition in that program, show that global
initialization establishes it, and require the call to preserve it.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

namespace Literal

/-- The string global used by the Clight translation. -/
def literalId (text : String) := LP64ClightContext.sourceIdentifier (ToClight.stringSymbol text)

/-- The program's literal has been initialized and its bytes are intact. -/
def Ready (p : CheckedProgram) (text : String) (m : Memory.State) : Prop :=
  ∃ b, (Global.ofProgram p.input).findSymbol (literalId text) = some b ∧
    m.validBlock b ∧ Global.GeneratedStringReadback m b text

/-- Allocating a frame or another object preserves the initialized bytes. -/
theorem Ready.keep {p : CheckedProgram} {text : String} {m out : Memory.State}
    (ready : Ready p text m) (kept : m.PreservesExistingBlocks out) :
    Ready p text out := by
  obtain ⟨b, found, valid, read⟩ := ready
  refine ⟨b, found, kept.validBlock valid, ?_⟩
  unfold Global.GeneratedStringReadback Global.BytesReadback
  rw [← kept.loadBytes valid]
  exact read

end Literal

/-- A header body that uses a C literal. The literal is available after
initialization and remains available after the call. A concrete initial
memory and call rule out a vacuous precondition. -/
structure RefinesLiteral (step : Step) (text : String) (code : Code) : Prop where
  /-- The program initializes the expected global bytes. -/
  initial : ∀ ⦃p m⦄, code.In p → Global.initialMemory p.input = some m → Literal.Ready p text m
  /-- For every execution of the source step, the C body returns its result. -/
  run : ∀ ⦃p : CheckedProgram⦄, code.In p →
    ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃runtime : Interface⦄ ⦃ghost : MpzGhost⦄,
      ContractLayer.IncludesOf code.contracts runtime ghost →
      ∀ ⦃args s t r⦄, step args s t r →
        ClightCallRunAt (fun _ _ m => Literal.Ready p text m) p runtime ids code.function (fun _ => True)
          (presentBy code.dropped args) s t r
  /-- No contract assumes the behavior of the wrapper itself. -/
  foreign : ∀ c ∈ code.contracts, c.spec.name ≠ code.symbol
  /-- One source call has a matching memory and arguments after initialization. -/
  covered : ∃ (p : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
      (w : BlockAllocation) (m : Memory.State), ∃ args s t r vs,
    code.In p ∧ Global.initialMemory p.input = some m ∧ step args s t r ∧
    AllocationStateRelation ids (fun _ => False) w s m ∧
    w.ArgumentsRelation (presentBy code.dropped args) vs ∧
      ∀ runtime, ArgumentsCasted p runtime m (code.function.parameters.map Prod.snd) vs

end CertiLean.Tactic.Header.Inline
