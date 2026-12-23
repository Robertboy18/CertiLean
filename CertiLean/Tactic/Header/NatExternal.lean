/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.External
import CertiLean.Simulation.Concrete.Call.NatCalls
import CertiLean.Runtime.Contract.NatCall
import CertiLean.Tactic.Header.NatArithRun

/-!
# The external calls of the exported `Nat` runtime functions, under their contracts

`lean_nat_pow`, `lean_nat_gcd`, `lean_nat_log2` and `lean_nat_powmod` (lean.h:1879-1883) are
exported runtime functions, and `lean_nat_shiftl` (lean.h:1891-1908) is a `static inline` wrapper
of `lean.h` that calls the exported runtime function `lean_nat_big_shiftl` (lean.h:1877) unless the
result is a tagged number. None of them is a header row: the checked program declares each as an
`EF_external` declaration, called on every tuple of arguments, so the contract of
`lean_nat_shiftl` covers the whole wrapper. Their contracts are the entries
`Contract.NatCall.family.entry op` of one family over
the table `Source.Model.NatCallOp`.

* `natOf_of_natReps`: the tie reads values related to representations of numbers as those numbers,
  pointwise.
* `CallInvariant`: an invariant under which the calls of the table run: it gives the MPZ tie, the
  steps that keep every existing block keep it, and it grows with a fresh MPZ object of count 1.
  `CallInvariant.mpzTied`: the MPZ tie `MpzTied ghost entry` is one at every ghost of the route.
* `callRunAt_of_domain`: **the external call of a runtime function that builds a number.** For
  every contract family whose outcomes are those of `Contract.NatArith.Returns`, the external call
  of a member whose call is one of its domain at the number `n` and builds its result refines the
  literal evaluation of `n` under every invariant of the calls of the table. One proof for both
  families below.
* `callRunAt`: its instance at the slow paths of `Contract.NatArith.family` other than `mod`, on
  the pairs that are not two tagged words, under the MPZ tie.
* `step_callRunAt`: **every source step of the table has the external call of its contract.**
  At every runtime that includes the contracts of the family at a ghost of the route
  (`MpzGhost.Route`), a step of `op` (`Source.Model.NatCallOp.Step`) has the external call of the
  contract of `op` under every invariant of the calls of the table (`ExternalCallRunAt`). The
  contract returns the tagged word below `2 ^ 63` and one fresh MPZ object from `2 ^ 63` on
  (`Contract.NatArith.Builds`); `NatArithRun.literalReturn` relates either to the source result
  (`callRunAt_of_domain`). One proof for every operation of the table.
* `natCallsRefineAtWith`: in every program that defines the C name of each operation of the table
  as an `EF_external` declaration of its contract, the calls of the table refine under every
  invariant of the calls of the table (`NatCallsRefineAt`) at every call relation within the closed
  calls over the primitives with the `Nat` calls. `natCallsRefineAt` is its instance at the MPZ
  tie.
-/

namespace CertiLean.Tactic.Header.NatExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The tie reads values related to representations of the numbers `ns` as `ns`, pointwise
(`MpzGhost.natOf_of_natRep`). -/
theorem natOf_of_natReps {ghost : MpzGhost} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (ties : ghost.Ties allocation state.heap memory) {sources : List SourceValue}
    {targets : List Value} {ns : List Nat}
    (reps : List.Forall₂ (fun v n => Source.Model.NatRep state n v) sources ns)
    (related : allocation.ArgumentsRelation sources targets) :
    List.Forall₂ (fun x a => ghost.natOf memory x = some a) targets ns := by
  induction related generalizing ns with
  | nil => cases reps; exact .nil
  | cons relatedX _ tail =>
    cases reps with
    | cons rep reps => exact .cons (MpzGhost.natOf_of_natRep ties rep relatedX) (tail reps)

/-- An invariant `good` of the world, the source state and the memory under which the calls that
build a number run, at the ghost `ghost` and the entry world `entry`: it gives the MPZ tie
`MpzTied ghost entry` (`tie`), every step that keeps the source state and every existing block
keeps it (`keeps`), and it grows with the fresh MPZ object of an integer `i` at a later world one
source address larger whose block the ghost reads as `i`, with the count 1 in a writable `m_rc`
field (`grows`). The object of a natural number `n` is the one of the integer `n`, by definition.
The MPZ tie itself is one at every ghost of the route (`CallInvariant.mpzTied`). -/
structure CallInvariant (projectionIds : ProjectionHeaderClight.Identifiers) (ghost : MpzGhost)
    (entry : BlockAllocation)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  /-- The invariant gives the MPZ tie. -/
  tie : ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
    ⦃memory : Memory.State⦄, good allocation state memory →
      MpzTied ghost entry allocation state memory
  /-- A step that keeps the source state and every existing block keeps the invariant. -/
  keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
    AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory
  /-- The allocation of the fresh MPZ object of an integer keeps the invariant. -/
  grows : ∀ ⦃i : Int⦄ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
    AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory → allocation.Extends laterAllocation →
        laterAllocation.sourceNext = allocation.sourceNext + 1 →
          memory.PreservesExistingBlocks laterMemory →
            ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) = some i →
              DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation (state.allocate (Source.Model.intObject i)).1 laterMemory

/-- **The MPZ tie is an invariant of the calls of the table** at every ghost of the route: it is
kept by the steps that keep every existing block (`MpzTied.of_preservesExistingBlocks`) and grows
with the fresh MPZ object (`NatArithRun.mpzTied_grows`). -/
theorem CallInvariant.mpzTied {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} [route : ghost.Route entry] :
    CallInvariant projectionIds ghost entry (MpzTied ghost entry) where
  tie _ _ _ tied := tied
  keeps _ _ _ _ _ _ relation tied extension preserved :=
    MpzTied.of_preservesExistingBlocks route.framed relation tied extension preserved
  grows _ _ _ _ _ _ _ relation tied extension laterNext preserved reading _ _ :=
    NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading

/--
**The external call of a runtime function that builds a number refines its literal evaluation.**
Let `family` be a contract family over numbers whose outcomes are those of
`Contract.NatArith.Returns`, let the runtime include its contracts at a ghost `ghost` of the route
at `entry`, let `good` be an invariant of the calls of the table there (`CallInvariant`), and let
every list of values related to the arguments at a memory that the ghost ties to the heap be a
call of the domain of the member `s` at the number `n` whose effect builds the result (`domain`).
Then the literal evaluation of `n` from `state` to `finalState` with the result `result` has an
`ExternalCallRunAt good` of the external of the contract of `s`, at every list of parameter types:
the tie of the invariant gives the arguments to the ghost (`NatArithRun.mpzTied_reads`), the
contract returns the result of `Contract.NatArith.Builds` with the empty trace
(`Contract.Family.call_returns`), and `NatArithRun.literalReturn` relates it to `result`, the
invariant kept (`CallInvariant.keeps`) or grown by the fresh object (`CallInvariant.grows`).
-/
theorem callRunAt_of_domain {S : Type} {family : Contract.Family S Nat}
    (returns_eq : family.Returns = Contract.NatArith.Returns) {s : S} {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} [ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good)
    (includes : ContractLayer.IncludesOf family.entries runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {n : Nat}
    (domain : ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄ ⦃targets : List Value⦄,
      ghost.Ties allocation state.heap memory → allocation.ArgumentsRelation arguments targets →
        family.Domain s ghost memory targets n ∧ family.effect s targets = .built)
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
      (.nat n) state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds (family.entry s).external parameterTypes
      resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues relation holds valid related _
  obtain ⟨admits, ties⟩ := NatArithRun.mpzTied_reads family relation (invariant.tie holds)
    (Memory.State.PreservesExistingBlocks.refl memory)
  obtain ⟨inDomain, effect⟩ := domain ties related
  obtain ⟨resultValue, finalMemory, external, returns⟩ :=
    family.call_returns includes admits (s := s) (arguments := argumentValues) inDomain
      (by rw [effect]; trivial)
  have builds : Contract.NatArith.Builds ghost memory n resultValue finalMemory := by
    rw [effect, returns_eq] at returns
    exact returns
  have fresh : Source.Model.bound ≤ n → ∃ block : Block,
      resultValue = .pointer block Offset.zero ∧ memory.nextBlock.toNat ≤ block.toNat ∧
        block.toNat < finalMemory.nextBlock.toNat ∧
        DecRef.CountAt finalMemory block Offset.zero 1 ∧
        finalMemory.validAccess .int32 block 0 .writable = true := by
    intro large
    rcases builds with ⟨fits, -, -⟩ | ⟨-, rfl, allocated, -, -, count, writable⟩
    · exact absurd large (Nat.not_le.mpr fits)
    · exact ⟨memory.nextBlock, rfl, Nat.le_refl _, allocated.freshBlockValid, count, writable⟩
  obtain ⟨finalAllocation, rest⟩ := NatArithRun.literalReturn
    (fun _ _ _ _ _ relation holds extension preserved =>
      invariant.keeps relation holds extension preserved)
    (fun n _ allocates _ _ _ _ _ relation holds extension laterNext preserved reading count
        writable => by
      subst allocates
      exact invariant.grows (i := n) relation holds extension laterNext preserved reading count
        writable)
    evaluation typed relation holds valid
    (Memory.State.PreservesReservedBlocks.refl reserved memory) builds.preservesExistingBlocks
    builds.natOf fresh
  exact ⟨_, resultValue, finalMemory, finalAllocation, external, rest⟩

/--
**The external call of a slow path refines the literal evaluation of its number.** Let `op` be an
operation of `Contract.NatArith` other than `mod` (whose runtime function may retain its argument),
let the runtime include the contracts of `Contract.NatArith.family` at a ghost `ghost` of the route
at `entry`, let `va` and `vb` represent `a` and `b` at `state` (`NatRep`), let the runtime function
return on `a` and `b` (`op.Guard a b`) and let no pair of values related to `va` and `vb` be two
tagged words (`called`: `lean.h` calls the slow path on no other pair). Then the literal evaluation
of `op.apply a b` has an `ExternalCallRunAt (MpzTied ghost entry)` of the external of the contract
of the slow path of `op`, at every list of parameter types: `callRunAt_of_domain` at the MPZ tie
(`CallInvariant.mpzTied`).
-/
theorem callRunAt {op : Contract.NatArith} (built : op ≠ .mod)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry]
    (includes : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {va vb result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {a b : Nat} (ha : Source.Model.NatRep state a va) (hb : Source.Model.NatRep state b vb)
    (called : ∀ ⦃allocation : BlockAllocation⦄ ⦃x y : Value⦄, allocation.ValueRelation va x →
      allocation.ValueRelation vb y → ¬ (Contract.IsTaggedWord x ∧ Contract.IsTaggedWord y))
    (guard : op.Guard a b)
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64
      (.nat (op.apply a b)) state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt (MpzTied ghost entry) program runtime projectionIds
      (Contract.NatArith.family.entry (.big op)).external parameterTypes resultTyped [va, vb]
      state finalState result :=
  callRunAt_of_domain rfl CallInvariant.mpzTied includes (fun _ _ _ ties related => by
      obtain _ | ⟨relatedX, _ | ⟨relatedY, _ | _⟩⟩ := related
      refine ⟨⟨_, _, a, b, rfl, called relatedX relatedY, MpzGhost.natOf_of_natRep ties ha relatedX,
        MpzGhost.natOf_of_natRep ties hb relatedY, guard, rfl⟩, ?_⟩
      cases op <;> first | rfl | exact absurd rfl built)
    evaluation typed

/--
**Every source step of the table of the exported `Nat` functions has the external call of its
contract.** Let the runtime include the contracts of `Contract.NatCall.family` at a ghost `ghost`
of the route at `entry`, let `good` be an invariant of the calls of the table there
(`CallInvariant`), and let `op.Step arguments state finalState result` hold: the arguments
represent the numbers `ns` (`NatRep`), the runtime function returns on them (`op.Guard ns`), and
`result` is the literal evaluation of `op.apply ns`. Then the step has an
`ExternalCallRunAt good` of the external of the contract of `op`, at every list of parameter
types: `callRunAt_of_domain`, where the tie reads the arguments as `ns` (`natOf_of_natReps`) and
every call of the family builds its result. One proof for every operation of the table and every
invariant.
-/
theorem step_callRunAt (op : Source.Model.NatCallOp) {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {entry : BlockAllocation} [ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good)
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (step : op.Step arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.NatCall.family.entry op).external parameterTypes resultTyped
      arguments state finalState result := by
  obtain ⟨ns, reps, guard, evaluation⟩ := step
  exact callRunAt_of_domain rfl invariant includes
    (fun _ _ _ ties related => ⟨⟨ns, natOf_of_natReps ties reps related, guard, rfl⟩, rfl⟩)
    evaluation typed

/-- **The calls of the exported `Nat` runtime functions refine under every invariant of the calls
of the table, over every call relation with the `Nat` calls.** In every program whose definition
at the identifier of the C name `op.symbol` of an operation `op` of the table is an `EF_external`
declaration of the contract
`Contract.NatCall.family.entry op` (`defines`, at any parameter types, result type and calling
convention), at every runtime that includes the contracts of the family at a ghost of the route,
the calls of the table refine under every invariant `good` of the calls of the table
(`CallInvariant`, `NatCallsRefineAt`) at every call relation `R` within the closed calls of `P`
over `q` with the `Nat` calls, where `q` has no call of the name of an operation that `primitives`
has no call of (`lift`): a call of `op` at a name that no declaration of `P` has and
that has no call in `primitives` is a step of `op` (`Source.Model.CallTable.step_of_closedCall`),
which keeps the locals (`Source.Model.NatCallOp.Step.reads`) and has the external call of the
contract (`step_callRunAt`), a call run of the declaration (`ExternalCallRunAt.fundefCallRunAt`)
on every argument, since the callee drops none (`presentEntries_of_present`). -/
theorem natCallsRefineAtOver {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good) {directContext : Direct.Context}
    {caller : Clight.Function} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives q : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external
                parameterTypes resultType convention)
    (lift :
      ∀ (op : Source.Model.NatCallOp) values state finalState result,
        ¬ primitives.call op.name values state finalState result →
          ¬ q.call op.name values state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          q.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result) :
    NatCallsRefineAt good program runtime projectionIds P primitives
      directContext caller R := by
  intro _ call op named symbol outside stuck present values state finalState result typed
  have symbol : call.cName = op.symbol := symbol
  have named' : call.name = op.name := named
  have step : op.Step values state finalState result :=
    Source.Model.CallTable.step_of_closedCall (T := Source.Model.NatCallOp.table) (p := q) named
      outside
      (fun vs s s' r called =>
        lift op vs s s' r (fun prim => stuck vs s s' r (named' ▸ prim)) (named' ▸ called))
      (closed _ _ _ _ _ typed.2)
  obtain ⟨parameterTypes, resultType, convention, fundef_eq⟩ :=
    defines op call.identifier call.fundef (symbol ▸ call.identifierResolution) call.member
  have types_eq : call.parameterTypes = parameterTypes := by
    have fundefTyped := call.fundefTyped
    rw [fundef_eq] at fundefTyped
    exact (Clight.CType.function.inj fundefTyped).1.symm
  rw [presentEntries_of_present present, fundef_eq, types_eq]
  exact ⟨step.reads, (step_callRunAt op invariant includes step fun ⟨d, member, same⟩ =>
    absurd same (outside d member)).fundefCallRunAt resultType convention⟩

/-- **The calls of the exported `Nat` runtime functions refine under every invariant of the calls
of the table.** In every program whose definition at the identifier of the C name `op.symbol` of an
operation `op` of the table is an `EF_external` declaration of the contract
`Contract.NatCall.family.entry op` (`defines`, at any parameter types, result type and calling
convention), at every runtime that includes the contracts of the family at a ghost of the route,
the calls of the table refine under every invariant `good` of the calls of the table
(`CallInvariant`, `NatCallsRefineAt`) at every call relation `R` within the closed calls of `P`
over `primitives` with the `Nat` calls: a call of `op` at a name that no declaration of `P` has and
that has no call in `primitives` is a step of `op` (`Source.Model.CallTable.step_of_closedCall`),
which keeps the locals (`Source.Model.NatCallOp.Step.reads`) and has the external call of the
contract (`step_callRunAt`), a call run of the declaration (`ExternalCallRunAt.fundefCallRunAt`)
on every argument, since the callee drops none (`presentEntries_of_present`). It is
`natCallsRefineAtOver` at `q := primitives`. -/
theorem natCallsRefineAtWith {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : CallInvariant projectionIds ghost entry good) {directContext : Direct.Context}
    {caller : Clight.Function} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external
                parameterTypes resultType convention)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result) :
    NatCallsRefineAt good program runtime projectionIds P primitives
      directContext caller R :=
  natCallsRefineAtOver invariant includes defines (fun _ _ _ _ _ => id) closed

/-- **The calls of the exported `Nat` runtime functions refine under the MPZ tie**
(`natCallsRefineAtWith` at `CallInvariant.mpzTied`). -/
theorem natCallsRefineAt {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [ghost.Route entry] {directContext : Direct.Context}
    {caller : Clight.Function} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external
                parameterTypes resultType convention)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result) :
    NatCallsRefineAt (MpzTied ghost entry) program runtime projectionIds P primitives
      directContext caller R :=
  natCallsRefineAtWith CallInvariant.mpzTied includes defines closed

end CertiLean.Tactic.Header.NatExternal
