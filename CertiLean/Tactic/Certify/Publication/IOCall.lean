/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOStore
public import CertiLean.Tactic.Certify.Route.Built

/-! # Calling a registered supplier and publishing its successful result

The checked function call ends at its actual return. Starting from
that memory, the successful assignment, walk and release describe the
memory effects of the registered statement group. They do not assert
an external call for a pointer mark in the scalar-only main layer.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- A writable, reserved LP64 slot for this exact registered symbol.
All global blocks are below the current allocation frontier. -/
def Slot (p : Clight.ProgramInput) (symbol : String) (reserve : Block → Prop)
    (w : BlockAllocation) (m : Memory.State) : Prop :=
  (∀ id block, (Global.ofProgram p).findSymbol id = some block →
    block.toNat < w.targetNext.toNat) ∧
    ∃ slot, (Global.ofProgram p).findSymbol (LP64ClightContext.sourceIdentifier symbol) = some slot ∧
      reserve slot ∧ m.validAccess .int64 slot 0 .writable = true

/-- The slot in the returned memory can be filled, with the tie and
every other reserved block retained when the IO wrapper is released. -/
def Installed (p : CheckedProgram) (symbol : String) (need : RouteNeeds) (codes : Name → Value)
    (r a b : SourceAddress) (tag : Nat) (xs : List Nat)
    (reserve : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∃ slot n, (Global.ofProgram p.input).findSymbol (LP64ClightContext.sourceIdentifier symbol) =
      some slot ∧
    Stores dispatcherIds p.input w r a slot m n ∧
    TieHeld dispatcherIds reserve 0
      (RouteTie { toRouteNeeds := need } codes (RouteStrings p)
        (MpzGhost.withMalloc w s.heap).headed w) w ((marked s a b tag xs).eraseObject r) n ∧
    n.load .int64 slot 0 = some (.pointer (w.embedding a) Offset.zero) ∧
    m.PreservesReservedBlocks (fun block => reserve block ∧ block ≠ slot) n

/-- Specialize a supplier's checked built-memory result to one execution
with the erased world argument. The Clight call, including its traces,
is the one from the original refinement. No value is required in the
slot before the call, and no memory is assumed after it. -/
theorem Registered.call {input : Closing.Input} {key : Name} {symbol : String}
    {need : RouteNeeds} {codes : Name → Value} {p : CertiLean.Runtime.Primitives}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {s entry final : CertiLean.Runtime.State} {r a b : SourceAddress} {tag : Nat} {xs : List Nat}
    (known : Registered input key symbol)
    (drops : need.drops = true)
    (runs : BuiltRuns need codes warm input.program runtime p input.function
      input.declaration input.code)
    (typed : ParametersTyped input.declaration.params.toList [.erased])
    (bound : bindParams (CertiLean.Runtime.model p) input.declaration.params.toList [.erased]
      (Source.Model.enter s) = some entry)
    (omitted : nonvoidEntries input.declaration.params.toList [CertiLean.Runtime.Value.erased] = [])
    (run : Exec (CertiLean.Runtime.model p) .empty entry input.code (.returned (.heap r) final))
    (shape : Returned (Source.Model.leave s final) r a b tag xs)
    (fresh : s.next ≤ b) :
    Registered input key symbol ∧
      CallRunsIn (fun reserve w s m =>
          BuiltMemory need codes input.program warm reserve w s m ∧
            Slot input.program.input symbol reserve w m)
        (fun reserve w s m =>
          BuiltMemory need codes input.program warm reserve w s m ∧
            Installed input.program symbol need codes r a b tag xs reserve w s m)
        input.program runtime input.function (GeneratedValueType · input.declaration.type)
        [] s (Source.Model.leave s final) (.heap r) := by
  refine ⟨known, ?_⟩
  have call := runs _ _ _ _ _ typed bound run
  rw [omitted] at call
  intro reserve start m args init related casted caller locals temps k tmp
  obtain ⟨before, globals, slot, named, inside, writable⟩ := init
  obtain ⟨word, n, w, traces, steps, ext, digits, kept, after, rel, valid⟩ :=
    call reserve start m args before related casted caller locals temps k tmp
  have new : start.sourceNext ≤ b := before.1.sourceNext_eq ▸ fresh
  have canWrite := ((kept.agrees slot inside).validAccess .int64 0 .writable).symm.trans writable
  obtain ⟨last, stored, held, read, frame⟩ := shape.install
    (MpzGhost.withMalloc_framed _ _) (need := { toRouteNeeds := need }) drops ext new globals
    inside canWrite (after.1.tieHeld dispatcherIds)
  exact ⟨word, n, w, traces, steps, ext, digits, kept,
    ⟨after, slot, last, named, stored, held, read, frame⟩, rel, valid⟩

end CertiLean.EndToEnd.IOPublication
