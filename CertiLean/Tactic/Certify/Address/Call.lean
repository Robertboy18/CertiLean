/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Observation
public import CertiLean.Tactic.Certify.CheckedTable.Run
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Tactic.Certify.Route.Arrays

/-!
# The external LP64 address reader

Only an external prototype may use this rule. The checked header body
preserves the token. A separate host operation supplies its numeric
representation from a fixed placement. The caller's unsigned comparisons
and conversions remain the original internal Clight functions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation

open CertiLean.Tactic.Header.Inline.ObjectBody (object size)

/-- The concrete address cast is a read at any continuation and in any
model of the runtime functions. -/
def Cast (m : Memory.State) (v : Value) : Prop :=
  ∀ program rt, CertiLean.Runtime.Header.Inline.Reads program rt m
    Tactic.Header.Inline.Address.code.function [v] v

/-- A returning observation of a represented object leaves memory alone.
The word is determined by the placement of its exact block and offset. -/
def entry (p : Placement) : Contract.Entry where
  spec := ⟨"lean_ptr_addr", [object], size⟩
  rule _ args m r out := ∃ v x, args = [v] ∧ Cast m v ∧ p.word v = some x ∧
    r = .long x ∧ out = m

variable {p : Placement} {base initial : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {ids : ProjectionHeaderClight.Identifiers}
  {args : List SourceValue} {s t : CertiLean.Runtime.State} {r : SourceValue}

/-- The existing allocation relation suffices at every call site. An
initial object is still mapped to its original block. The result is the
same USize on every permitted return, with no change to the heap. -/
theorem refines (fixed : base.Extends initial) (step : Step p base args s t r) :
    EntryRefines (WithCounts 0 (RouteTie need codes strings ghost initial)) ids
      (entry p) ghost (presentBy [true, false] args) s t r := by
  obtain ⟨a, x, ⟨erased, rfl, obj, rfl⟩, _, read, rfl⟩ := step
  refine .of_part rfl fun reserved w m words relation held valid related => ?_
  change w.ArgumentsRelation [a] words at related
  cases related with
  | @cons _ v _ _ arg rest =>
    cases rest
    have cast : Cast m v := fun _ _ =>
      Tactic.Header.Inline.Address.read_address obj arg.representation
    have word := read.target (fixed.trans held.2.mpz.1) arg
    refine ⟨⟨.long x, m, ⟨v, x, rfl, cast, word, rfl, rfl⟩, trivial⟩, ?_⟩
    rintro _ _ ⟨⟨u, y, same, _, value, rfl, rfl⟩, _⟩
    cases same
    obtain rfl := Option.some.inj (word.symm.trans value)
    exact ⟨w, StepsTo.refl relation held, ⟨.usize _, trivial⟩⟩

/-- The counted call has exactly the single, borrowed C argument. -/
theorem run {program : CheckedProgram} {rt : Runtime.Interface}
    (fixed : base.Extends initial) (contracts : ContractLayer.IncludesOf [entry p] rt ghost)
    {typed : SourceValue → Prop} (step : Step p base args s t r) (type : typed r) :
    FundefCallRunAt (WithCounts 0 (RouteTie need codes strings ghost initial)) program rt ids
      (entry p).fundef [object] typed (presentBy [true, false] args) s t r :=
  (EntryRefines.externalCallRunAt contracts (List.mem_singleton_self _)
    (refines fixed step) type).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.Address
