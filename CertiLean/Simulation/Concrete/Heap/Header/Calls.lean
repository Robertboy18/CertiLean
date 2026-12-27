/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.ExternLink
public import CertiLean.Simulation.Concrete.Heap.Counted.Steps

/-!
# Counted calls of the header-row externs and the narrow conversions

A call of an extern with a header row keeps the source state (`Header.Prim.rowCall?`), and so does
a call of `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` or an alias with the same C function
(`Source.Model.Prim.uintToNat_inv`). The Clight function of its table body returns in a memory
that preserves every block of the calling memory (`Computes.callReturn`). So the count words of
the caller's heap objects survive the call (`CountsReady.preserveTarget`), and these calls are
counted runs at every headroom:

* `Header.CountedClightCallRun.of_computes`: a source call from `state` back to `state` whose
  related argument values make a Clight function compute (`Computes`) a value related to the
  result is a `CountedClightCallRun` of that function from every headroom to the same headroom.
* `Header.countedCallsRefine_links`: for a module that declares no header-row extern, a map
  `functions` and a list `links` of names with the functions of their table bodies
  (`Header.HeaderLink`), the modeled extern calls of names that `functions` does not map are
  `CountedCallsRefine` at every headroom over the map that takes the function of `functions`, else
  the function of `links`.
* `Header.countedCallsRefine_externLinks`: the same for the program of a certificate with its
  literal header and a list of header-row and conversion links (`Header.ExternLink`), for every
  module that declares no modeled extern (`Source.primNames`): a header-row link by
  `countedCallsRefine_links` at the link alone, a conversion link by
  `Clight1Literal.uintToNat_computes_word` (no small-Nat-bound premise on the word).

All results are operational refinement statements (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Header

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline

/-- **A computing call is a counted Clight call run.** A source call from `state` back to `state`
with result `result` satisfying `resultTyped`, such that argument values related to `arguments`
(in any world) make `function` compute (`Computes`) a value related to `result` in every world,
has a `CountedClightCallRun` of `function` from every `headroom` to the same `headroom`: the call
returns to the caller's frame in a memory that preserves every block of the calling memory
(`Computes.callReturn`), so `AllocationStateRelation` and `CountsReady headroom` hold again after
the return (`CountsReady.preserveTarget`). `ClightCallRun.of_computes` is the form without
counts. -/
theorem CountedClightCallRun.of_computes
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {headroom : Nat}
    {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (computes :
      ∀ (allocation : BlockAllocation) (argumentValues : List Value),
        allocation.ArgumentsRelation arguments argumentValues →
          ∃ v, Computes program runtime function argumentValues v ∧
            ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v)
    (typed : resultTyped result) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom headroom
      arguments state state result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    callerTemporary relation counts reservedValid argumentsRelation _
  obtain ⟨v, run, valueRelated⟩ := computes allocation argumentValues argumentsRelation
  obtain ⟨finalMemory, preservation, steps⟩ := run.callReturn memory
  obtain ⟨traces, steps⟩ := steps caller callerTemporary callerLocals callerTemps continuation
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨v, finalMemory, laterAllocation, traces, steps, extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation,
    counts.preserveTarget relation extension preservation, valueRelated laterAllocation, typed⟩

/--
**The header-row externs are counted calls over a module linked with their table bodies.**

For a module `P` that declares no header-row extern (`undeclared`), a map `functions`, a list
`links` of names with Clight functions, each the function of the table body of its name over
an injective naming (`HeaderLink`), and a call relation `calls` whose calls are modeled extern
steps (`Source.Model.Prim`, `modeled`) of names that `functions` does not map (`unmapped`),
the typed calls of `calls` are `CountedCallsRefine` at every `headroom` over the map that takes
the function of `functions` at every name it maps and the function of `links` (`List.lookup`) at
every other name. A call of a linked name keeps the source state and is the row call of the name
(`Prim.rowCall?`); its table body computes the result from the related arguments
(`computes_of_rowCall?`) and returns in a memory that preserves every block of the calling memory
(`Computes.callReturn`), so `AllocationStateRelation` and `CountsReady headroom` hold again after
the return (`CountsReady.preserveTarget`, `CountedClightCallRun.of_computes`).
-/
theorem countedCallsRefine_links
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions : Name → Option Clight.Function}
    {links : List (Name × Clight.Function)}
    {headroom : Nat}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (linked : ∀ link ∈ links, HeaderLink link.1 link.2)
    (undeclared : ∀ d ∈ P, Source.rowOf? d.name = none)
    (modeled :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (unmapped :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds P
      (fun name => (functions name).or (links.lookup name)) headroom calls := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  change (functions name).or (links.lookup name) = some function at mapped
  rw [unmapped name arguments state finalState result call, Option.none_or] at mapped
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
  obtain ⟨body, ident, found, injective, rfl⟩ :=
    linked (name, function) (List.mem_append_right before List.mem_cons_self)
  have named := rowOf?_of_rowBodyOf? found
  obtain ⟨rfl, rowCall⟩ := Prim.rowCall? named (modeled _ _ _ _ _ call)
  refine ⟨fun _ => rfl, CountedClightCallRun.of_computes
    (fun _ _ related => computes_of_rowCall? found injective rowCall related) ?_⟩
  rintro ⟨d, member, rfl⟩
  rw [undeclared d member] at named
  cases named

/--
**The header-row externs and the narrow conversions are counted calls over a module linked with
their table bodies.**

For the program `program` of a certificate `certified` (`checkedProgramInput`) and its literal
header `header`, at every runtime interface and projection identifiers, for a module `P` that
declares no modeled extern (`Source.primNames`, `undeclared`), a map `functions`, a list `links`
of names with Clight functions with `ExternLink` of each, and a call relation `calls` whose calls
are modeled extern steps (`Source.Model.Prim`, `modeled`) of names that `functions` does not map
(`unmapped`), the typed calls of `calls` are `CountedCallsRefine` at every `headroom` over the map
that takes the function of `functions` at every name it maps and the function of `links`
(`List.lookup`) at every other name. A header-row link is `countedCallsRefine_links` at the link
alone. A conversion link (`Clight1Literal.uintToNatFunctions` over
`LP64ClightContext.sourceIdentifier`) is a call of `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat`
or an alias with the same C function on a word of its kind that keeps the state
(`Source.Model.Prim.uintToNat_inv`); its table body computes the tagged `Nat` of the word
(`Clight1Literal.uintToNat_computes_word`, with no small-Nat-bound premise on the word), so it is a
counted run (`CountedClightCallRun.of_computes`). A `USize.toNat` link
(`Clight1Literal.usizeToNatFunctions`, the header's `lean_usize_to_nat`) is a call of `USize.toNat`
or `USize.toBitVec` on a word `n` with `n.toNat < smallNatBound lean64`, the premise of its source
step (`Source.Model.Prim.usizeToNat_inv`), that keeps the state; `lean_usize_to_nat` computes the
tagged `Nat` of the word (`Clight1Literal.usizeToNat_computes`), so it is a counted run too. A
`UInt64.toNat` link (`Clight1Literal.uint64ToNatFunctions`, the body of `lean_uint64_to_nat`) is
likewise a call of `UInt64.toNat` or `UInt64.toBitVec` on such a word
(`Source.Model.Prim.uint64ToNat_inv`), computed by `Clight1Literal.uint64ToNat_computes`. The
theorem is silent about a call of `USize.toNat` or `UInt64.toNat` on a word of `2 ^ 63` or more,
which has no source step.
-/
theorem countedCallsRefine_externLinks
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions : Name → Option Clight.Function}
    {links : List (Name × Clight.Function)}
    {headroom : Nat}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (linked : ∀ link ∈ links, ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (modeled :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (unmapped :
      ∀ name arguments state finalState result,
        calls name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds P
      (fun name => (functions name).or (links.lookup name)) headroom calls := by
  intro name arguments state finalState result typedCall function mapped
  have unmappedName := unmapped name arguments state finalState result typedCall.2
  change (functions name).or (links.lookup name) = some function at mapped
  rw [unmappedName, Option.none_or] at mapped
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
  rcases linked (name, function) (List.mem_append_right before List.mem_cons_self) with
    row | found | found | found
  · have rows : ∀ d ∈ P, Source.rowOf? d.name = none := fun d member => by
      cases named : Source.rowOf? d.name with
      | none => rfl
      | some _ =>
        exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ (Source.rowOf?_mem named)))
          (undeclared d member)
    refine countedCallsRefine_links program runtime projectionIds (functions := functions)
      (links := [(name, function)]) (List.forall_mem_singleton.2 row) rows modeled unmapped name
      arguments state finalState result typedCall function ?_
    show (functions name).or ([(name, function)].lookup name) = some function
    rw [unmappedName, Option.none_or]
    exact List.lookup_cons_self
  · obtain ⟨kind, kindFound, rfl⟩ := Option.map_eq_some_iff.1 found
    have named := Clight1Literal.narrowToNat?_of_narrowToNatKind? kindFound
    obtain ⟨scalar, w, rfl, word, rfl, rfl⟩ :=
      Source.Model.Prim.uintToNat_inv named
        (Source.Model.Prim.toCanonical (modeled _ _ _ _ _ typedCall.2))
    obtain rfl := Source.ScalarKind.scalar_of_word? word
    obtain ⟨computes, small⟩ :=
      Clight1Literal.uintToNat_computes_word certified program checkedProgramInput header runtime
        LP64ClightContext.sourceIdentifier_injective
        (Clight1Literal.sourceIdentifier_usizeToNat header) rfl named w
    refine ⟨fun _ => rfl, CountedClightCallRun.of_computes (fun _ _ related => ?_) ?_⟩
    · rw [argumentValues_of_words? (kinds := [kind]) (words := (w, ())) (by cases kind <;> rfl)
        related]
      exact ⟨_, computes, fun _ => ⟨.tagged _ small, trivial⟩⟩
    · rintro ⟨d, member, rfl⟩
      exact (undeclared d member (List.mem_append_left _
        (mem_externNames_of_narrowToNat (Source.ScalarKind.mem_narrowToNatNames named)))).elim
  · have named := Clight1Literal.canonical_of_usizeToNatFunctions found
    rw [Clight1Literal.usizeToNatFunctions_eq header named] at found
    cases found
    have step := Source.Model.Prim.toCanonical (modeled _ _ _ _ _ typedCall.2)
    rw [named] at step
    obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.usizeToNat_inv step
    refine ⟨fun _ => rfl, CountedClightCallRun.of_computes (fun _ _ related => ?_) ?_⟩
    · rw [argumentValues_of_words? (kinds := [.usize]) (words := (n, ())) rfl related]
      exact ⟨_, Clight1Literal.usizeToNat_computes certified program checkedProgramInput header
        runtime small, fun _ => ⟨.tagged _ small, trivial⟩⟩
    · rintro ⟨d, member, rfl⟩
      exact (undeclared d member
        (List.mem_append_left _ (mem_externNames_of_usizeToNat named))).elim
  · have named := Clight1Literal.canonical_of_uint64ToNatFunctions found
    rw [Clight1Literal.uint64ToNatFunctions_eq header named] at found
    cases found
    have step := Source.Model.Prim.toCanonical (modeled _ _ _ _ _ typedCall.2)
    rw [named] at step
    obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uint64ToNat_inv step
    refine ⟨fun _ => rfl, CountedClightCallRun.of_computes (fun _ _ related => ?_) ?_⟩
    · rw [argumentValues_of_words? (kinds := [.uint64]) (words := (n, ())) rfl related]
      exact ⟨_, Clight1Literal.uint64ToNat_computes header certified program checkedProgramInput
        runtime small, fun _ => ⟨.tagged _ small, trivial⟩⟩
    · rintro ⟨d, member, rfl⟩
      exact (undeclared d member
        (List.mem_append_left _ (mem_externNames_of_uint64ToNat named))).elim

end CertiLean.CompCert.V318.Concrete.Runtime.Header
