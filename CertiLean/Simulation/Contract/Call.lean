/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.ExternLink
public import CertiLean.Simulation.Contract

/-!
# Call runs under the MPZ ghost of an entry

`ClightCallRun` (Simulation/Concrete/Call/Module.lean) quantifies over every world and memory
that `AllocationStateRelation` relates to the source state, and that relation leaves the memory
of MPZ objects unconstrained. A call of a comparison (`NatComparison`) needs the ghost ties at the
call point. `ClightCallRunAt good`, `ModuleCallRunAt good` and `CallsRefineAt good`
(Call/Module.lean) restrict the call run to the states of an invariant `good`; the contract route
takes the memory-reading invariant `MpzTied ghost entry` (Simulation/Contract.lean), and this module
states how it carries:

* `MpzGrown state finalState`: every MPZ object of `finalState` is one of `state` or at a fresh
  address (`MpzGrown.allocate`);
* `MpzGhost.Ties.of_mpzGrown`: a tie carries across a source step that grows the MPZ objects, and
  `MpzTied.of_preservesExistingBlocks`: the memory-reading invariant `MpzTied ghost entry` of a
  ghost with the frame law carries across a step that keeps the state and every existing block;
* `Header.ExternLink.computes`: a call of a linked header-row or conversion extern keeps the
  state, and argument values related to its arguments make the linked function compute
  (`Computes`) a value related to the result, so the call returns in a memory that preserves every
  existing block;
* `Header.callsRefineAt_externLinks`: `Header.callsRefine_externLinks` under every invariant that a
  call keeping the source state and every existing block keeps (at the tied invariant
  `MpzTied ghost entry` of a ghost with the frame law, `MpzTied.of_preservesExistingBlocks`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The source call from `state` to `finalState` grows the MPZ objects: every object of the heap of
`finalState` with the payload `.mpz value` is at an address whose object in the heap of `state`
has the payload `.mpz value` or at an address from `state.next` on (a fresh object). An
allocation grows them (`MpzGrown.allocate`).
-/
def MpzGrown (state finalState : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄ ⦃value : Int⦄,
    finalState.heap address = some object → object.payload = .mpz value →
      (∃ entryObject : CertiLean.Runtime.HeapObject,
        state.heap address = some entryObject ∧ entryObject.payload = .mpz value) ∨
      state.next ≤ address

/-- An allocation (`State.allocate`, at `state.next`) grows the MPZ objects. -/
theorem MpzGrown.allocate (state : CertiLean.Runtime.State)
    (object : CertiLean.Runtime.HeapObject) : MpzGrown state (state.allocate object).1 := by
  intro address stored _ found payload
  by_cases fresh : address = state.next
  · exact .inr (Nat.le_of_eq fresh.symm)
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state object address fresh] at found
    exact .inl ⟨stored, found, payload⟩

/--
The tie of a ghost across a source step that grows the MPZ objects (`MpzGrown`; an allocation
grows them, `MpzGrown.allocate`). Let `ghost` tie the heap of `state` through
`allocation` in `memory`, let every object of that heap lie below `allocation.sourceNext` and let
`state.next` be `allocation.sourceNext`. Then `ghost` ties the heap of `finalState` through every
later world `later` in `laterMemory` when it reads every address of `allocation` in `laterMemory`
as in `memory` (`same`) and reads every MPZ object of `finalState` at a fresh address at its block
of `later` (`fresh`).
-/
theorem MpzGhost.Ties.of_mpzGrown {ghost : MpzGhost} {allocation later : BlockAllocation}
    {state finalState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (ties : ghost.Ties allocation state.heap memory)
    (below : ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      state.heap address = some object → address < allocation.sourceNext)
    (next : state.next = allocation.sourceNext) (extension : allocation.Extends later)
    (grown : MpzGrown state finalState)
    (same : ∀ ⦃address : SourceAddress⦄, address < allocation.sourceNext →
      ghost.mpzOf laterMemory (allocation.embedding address) =
        ghost.mpzOf memory (allocation.embedding address))
    (fresh : ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄
      ⦃value : Int⦄, allocation.sourceNext ≤ address → address < later.sourceNext →
        finalState.heap address = some object → object.payload = .mpz value →
          ghost.mpzOf laterMemory (later.embedding address) = some value) :
    ghost.Ties later finalState.heap laterMemory := by
  intro address object value laterBelow found payload
  rcases grown found payload with ⟨entryObject, entryFound, entryPayload⟩ | grownAddress
  · have oldBelow := below entryFound
    have block : later.embedding address = allocation.embedding address :=
      extension.toBlock_eq oldBelow
    rw [block, same oldBelow]
    exact ties oldBelow entryFound entryPayload
  · exact fresh (by rw [← next]; exact grownAddress) laterBelow found payload

/-- The memory-reading invariant `MpzTied ghost entry` of a ghost with the frame law is kept by a
step that keeps the source state and every existing block: the tie carries to every memory that
preserves the blocks (`Framed.agrees` at the valid block of a source address) and the invariant
to every later world (`BlockAllocation.Extends.toBlock_eq`). -/
theorem MpzTied.of_preservesExistingBlocks {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied ghost entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    MpzTied ghost entry laterAllocation state laterMemory :=
  ⟨tied.1.trans extension, fun _ _ _ _ found payload => by
    have below := relation.heapAddressBelow found
    rw [extension.toBlock_eq below,
      framed.agrees (preserved.agrees _ (relation.heapBlockValid found))]
    exact tied.2 below found payload⟩

/-- A function that computes a tagged word from the Clight value of a word (`Header.scalarValue`)
computes it from every argument value related to the unboxed scalar of the word, in every world:
the argument value is the Clight value of the word (`Header.argumentValues_of_words?`), and the
tagged word of `payload < smallNatBound lean64` is related to `.tagged payload` in every world
(`ValueRelation.tagged`). It is the computing premise of `clightCallRun_tagged`. -/
theorem Clight1Literal.computes_tagged {program : CheckedProgram} {runtime : Runtime.Interface}
    {function : Clight.Function} {kind : Source.ScalarKind} {w : kind.Word} {payload : Nat}
    (small : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (computes :
      CertiLean.Runtime.Header.Inline.Computes program runtime function
        [Header.scalarValue kind w] (.long (taggedWord payload)))
    (allocation : BlockAllocation) (argumentValues : List Value)
    (related : allocation.ArgumentsRelation [.scalar (kind.scalar w)] argumentValues) :
    ∃ v, CertiLean.Runtime.Header.Inline.Computes program runtime function argumentValues v ∧
      ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation (.tagged payload) v := by
  rw [Header.argumentValues_of_words? (kinds := [kind]) (words := (w, ()))
    (by cases kind <;> rfl) related]
  exact ⟨_, computes, fun _ => ⟨.tagged _ small, trivial⟩⟩

/-- **A linked extern call computes.** For the program `program` of a certificate `certified`
(`checkedProgramInput`) and its literal header `header`, at every runtime interface, a modeled
extern step (`Source.Model.Prim`) of a name linked to `function` (`Header.ExternLink`) keeps the
state, and argument values related (in any world) to its arguments make `function` compute
(`Computes`) a value related to the result in every world: a header-row link by
`Header.computes_of_rowCall?` (`Header.Prim.rowCall?`), a narrow conversion by
`Clight1Literal.uintToNat_computes_word` at the naming `LP64ClightContext.sourceIdentifier`,
`USize.toNat` by `Clight1Literal.usizeToNat_computes` and `UInt64.toNat` by
`Clight1Literal.uint64ToNat_computes`, the conversions through `Clight1Literal.computes_tagged`.
These are the facts behind `Header.callsRefine_externLinks`; a computing call returns in a memory
that preserves every existing block (`Computes`). -/
theorem Header.ExternLink.computes
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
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
    {name : Lean.Name} {function : Clight.Function} (linked : Header.ExternLink name function)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.Model.Prim name arguments state finalState result) :
    finalState = state ∧
      ∀ (allocation : BlockAllocation) (argumentValues : List Value),
        allocation.ArgumentsRelation arguments argumentValues →
          ∃ v, CertiLean.Runtime.Header.Inline.Computes program runtime function
              argumentValues v ∧
            ∀ laterAllocation : BlockAllocation, laterAllocation.ValueRelation result v := by
  rcases linked with ⟨body, ident, found, injective, rfl⟩ | found | found | found
  · obtain ⟨rfl, rowCall⟩ := Header.Prim.rowCall? (Header.rowOf?_of_rowBodyOf? found) call
    exact ⟨rfl, fun _ _ related => Header.computes_of_rowCall? found injective rowCall related⟩
  · obtain ⟨kind, kindFound, rfl⟩ := Option.map_eq_some_iff.1 found
    have named := Clight1Literal.narrowToNat?_of_narrowToNatKind? kindFound
    obtain ⟨scalar, w, rfl, word, rfl, rfl⟩ :=
      Source.Model.Prim.uintToNat_inv named (Source.Model.Prim.toCanonical call)
    obtain rfl := Source.ScalarKind.scalar_of_word? word
    obtain ⟨computes, small⟩ :=
      Clight1Literal.uintToNat_computes_word certified program checkedProgramInput header runtime
        LP64ClightContext.sourceIdentifier_injective
        (Clight1Literal.sourceIdentifier_usizeToNat header) rfl named w
    exact ⟨rfl, Clight1Literal.computes_tagged small computes⟩
  · have named := Clight1Literal.canonical_of_usizeToNatFunctions found
    rw [Clight1Literal.usizeToNatFunctions_eq header named] at found
    cases found
    have step := Source.Model.Prim.toCanonical call
    rw [named] at step
    obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.usizeToNat_inv step
    exact ⟨rfl, Clight1Literal.computes_tagged (kind := .usize) small
      (Clight1Literal.usizeToNat_computes certified program checkedProgramInput header runtime
        small)⟩
  · have named := Clight1Literal.canonical_of_uint64ToNatFunctions found
    rw [Clight1Literal.uint64ToNatFunctions_eq header named] at found
    cases found
    have step := Source.Model.Prim.toCanonical call
    rw [named] at step
    obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uint64ToNat_inv step
    exact ⟨rfl, Clight1Literal.computes_tagged (kind := .uint64) small
      (Clight1Literal.uint64ToNat_computes header certified program checkedProgramInput runtime
        small)⟩

/-- A header function that only returns a value preserves every invariant
stable under block-preserving memory extension. The argument and result
relations can use different worlds because the call frame may allocate. -/
theorem ClightCallRunAt.of_computes
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    (keeps : ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (computes : ∀ (a : BlockAllocation) (words : List Value),
      a.ArgumentsRelation arguments words →
        ∃ v, CertiLean.Runtime.Header.Inline.Computes program runtime function words v ∧
          ∀ b : BlockAllocation, b.ValueRelation result v)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped arguments state state result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid argumentsRelation _
  obtain ⟨v, run, related⟩ := computes allocation argumentValues argumentsRelation
  obtain ⟨finalMemory, preservation, steps⟩ := run.callReturn memory
  obtain ⟨traces, steps⟩ := steps caller temporary callerLocals callerTemps continuation
  obtain ⟨laterAllocation, extension, _, laterRelation⟩ := relation.preserveTarget preservation
  exact ⟨v, finalMemory, laterAllocation, traces, steps, extension,
    preservation.preservesReservedBlocks reservedValid, laterRelation,
    keeps relation holds extension preservation, related laterAllocation, typed⟩

/-- **The header-row and conversion externs refine under every invariant that a block-preserving
call keeps.** `Header.callsRefine_externLinks` restricted to the states of an invariant `good` of
the world, the source state and the memory (`CallsRefineAt`), for every `good` that a call keeping
the source state and every existing block keeps (`keeps`: from a world related to the state, at
every later world and every memory that preserves the existing blocks;
`MpzTied.of_preservesExistingBlocks` at a ghost with the frame law). A linked call keeps the state
and computes (`Header.ExternLink.computes`), so it returns to the caller's frame
(`Computes.callReturn`) in a memory that preserves every existing block, related to the state in a later world
(`AllocationStateRelation.preserveTarget`), where `keeps` gives `good` again. The premises are
those of `Header.callsRefine_externLinks` and `keeps`. -/
theorem Header.callsRefineAt_externLinks
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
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
    {links : List (Lean.Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (keeps : ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory) :
    CallsRefineAt good program runtime projectionIds P (fun name => links.lookup name)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
  have link := linked (name, function) (List.mem_append_right before List.mem_cons_self)
  obtain ⟨rfl, computes⟩ :=
    link.computes certified program checkedProgramInput header runtime call
  refine ⟨fun _ => rfl, ClightCallRunAt.of_computes keeps computes ?_⟩
  rintro ⟨d, member, rfl⟩
  exact absurd link.mem_primNames (undeclared d member)

end CertiLean.CompCert.V318.Concrete.Runtime
