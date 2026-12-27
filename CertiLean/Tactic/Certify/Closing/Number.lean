/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.NumberExternal
public import CertiLean.Contract.Rows.OfNatLT
public import CertiLean.Contract.Rows.ToIntRoute
public import CertiLean.Contract.Rows.Within
public import CertiLean.EndToEnd.Closing.OfBitVec
public import CertiLean.Tactic.Certify.Table.Closing

/-!
# Closing calls of number operations

The signed conversions and the unsigned conversions with a bound check their
Clight bodies and helper definitions, at each kind of word on its own. The
consuming constructor and the trailing-zero counts check their external
signatures and use the allocation rules of integer arithmetic. The
two hash functions and the target word-size query check their external
signatures and touch no memory.

`Tactic.Certify.Number.callsRefineAt` is the refinement of all calls at every
invariant of the calls that build a number. The standalone route takes it at its
own tie (`calls`), the counted route at the tie of a counted body
(`Tactic/Certify/Route/Numbers.lean`).
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (BoundedWord NumberOp)
open CertiLean.Tactic.Header.NumberExternal
open Contract.Number (negative trailing)
open CertiLean.Tactic.Header.IntArithRun (lp64Identifiers)

namespace Tactic.Certify.Number

/-- The C callee for each source operation, including the shared unsigned header. -/
def callee : NumberOp → Clight.Fundef
  | .ofNatLT w => .internal (OfNatClight.clight1OfNatFunction (Contract.OfNat.clightKind w.kind)
      Contract.NatComparison.objectPointer (Contract.OfBitVec.lp64Identifiers w.kind))
  | .toInt kind => .internal (toIntFunction kind)
  | .negSucc => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (negative.entry ()).spec
  | .trailingZeros => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (trailing.entry .int).spec
  | .natTrailingZeros => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (trailing.entry .nat).spec
  | .mixHash w => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.MixHash.entry w).spec
  | .platformBits => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      Contract.platformBitsEntry.spec
  | .platformFlag q => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.Flag.entry q).spec
  | .constant q => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.BuildNumber.entry q).spec

/-- The C arguments are machine words or one Lean object. -/
def parameters : NumberOp → List Clight.CType
  | .toInt kind => [(Contract.OfNat.clightKind kind).width.type]
  | .mixHash w => (Contract.MixHash.entry w).spec.arguments
  | _ => [Contract.NatComparison.objectPointer]

/-- Every declaration present in the translation unit has its exact C body or
external signature. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : NumberOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
      some (callee op)

/-- For a present header check its helper definitions. External calls have no body. -/
def Checked (program : CheckedProgram) (op : NumberOp) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
    match op with
    | .ofNatLT w => Tactic.Header.OfNatLT.Slice program w.kind
        (Contract.OfBitVec.lp64Identifiers w.kind)
    | .toInt kind => ToIntSlice program kind
    | _ => True

/-- The compact definition checks for the operations. The conversions with a bound and the signed
conversions are checked once for each kind of word (`Checks.bounded`, `Checks.signed`). -/
structure Checks (program : CheckedProgram) : Prop where
  external : Externals program
  uint8 : Checked program (.ofNatLT (.word .uint8))
  uint16 : Checked program (.ofNatLT (.word .uint16))
  uint32 : Checked program (.ofNatLT (.word .uint32))
  uint64 : Checked program (.ofNatLT (.word .uint64))
  usize : Checked program (.ofNatLT (.word .usize))
  int8 : Checked program (.toInt .uint8)
  int16 : Checked program (.toInt .uint16)
  int32 : Checked program (.toInt .uint32)
  int64 : Checked program (.toInt .uint64)
  isize : Checked program (.toInt .usize)

/-- The check of a conversion with a bound is the one of the kind of its word: `USize.ofNat32` has
the C function of `USize.ofNatLT`, and `Char.ofNatAux` the one of `UInt32.ofNatLT`. -/
theorem Checks.bounded {program : CheckedProgram} (checks : Checks program) :
    ∀ w : BoundedWord, Checked program (.ofNatLT w)
  | .word .uint8 => checks.uint8
  | .word .uint16 => checks.uint16
  | .word .uint32 => checks.uint32
  | .word .uint64 => checks.uint64
  | .word .usize => checks.usize
  | .size32 => checks.usize
  | .char => checks.uint32

/-- The check of a signed conversion is the one of its kind. -/
theorem Checks.signed {program : CheckedProgram} (checks : Checks program) :
    ∀ kind : Source.ScalarKind, Checked program (.toInt kind)
  | .uint8 => checks.int8
  | .uint16 => checks.int16
  | .uint32 => checks.int32
  | .uint64 => checks.int64
  | .usize => checks.isize

/-- The slice of an unsigned conversion follows from the lookups of `lean_is_scalar`, of either form
of `lean_unbox` and, at a kind of 64 bits, of its helper, and from distinct definition names. -/
private theorem slice_of_lookups (kind : Source.ScalarKind) {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalar : program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (unbox : ∃ inline,
      program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).unbox =
      some (Tactic.Header.NatArithRun.unboxDefinition inline))
    (big : (Contract.OfNat.clightKind kind).wide = true →
      program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).big =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.Number.bigNat kind).spec))) :
    Tactic.Header.OfNatLT.Slice program kind (Contract.OfBitVec.lp64Identifiers kind) where
  namesNodup := nodup
  isScalarMember := EndToEnd.mem_of_lookup scalar
  unboxMember := unbox.imp fun _ => EndToEnd.mem_of_lookup
  isScalar_not_mem := by cases kind <;> decide +kernel
  unbox_not_mem := by cases kind <;> decide +kernel
  bigMember wide := EndToEnd.mem_of_lookup (big wide)
  big_not_mem := by cases kind <;> decide +kernel

/-- The slice of a conversion to a word below 64 bits, whose helper is never called. -/
theorem narrow_of_lookups (kind : Source.ScalarKind) (program : CheckedProgram)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (narrow : (Contract.OfNat.clightKind kind).wide = false)
    (scalar : program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (unbox : ∃ inline,
      program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).unbox =
      some (Tactic.Header.NatArithRun.unboxDefinition inline)) :
    Tactic.Header.OfNatLT.Slice program kind (Contract.OfBitVec.lp64Identifiers kind) :=
  slice_of_lookups kind nodup scalar unbox fun wide => by cases narrow.symm.trans wide

/-- The slice of a conversion to a word of 64 bits. -/
theorem wide_of_lookups (kind : Source.ScalarKind) (program : CheckedProgram)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalar : program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (unbox : ∃ inline,
      program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).unbox =
      some (Tactic.Header.NatArithRun.unboxDefinition inline))
    (big : program.input.definitions.lookup (Contract.OfBitVec.lp64Identifiers kind).big =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.Number.bigNat kind).spec))) :
    Tactic.Header.OfNatLT.Slice program kind (Contract.OfBitVec.lp64Identifiers kind) :=
  slice_of_lookups kind nodup scalar unbox fun _ => big

/-- A signed conversion calls the shared signed header, which calls
`lean_box` or the existing signed MPZ allocator. -/
theorem toInt_of_lookups (kind : Source.ScalarKind) (program : CheckedProgram)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (convert : program.input.definitions.lookup lp64Identifiers.int64ToInt =
      some (.function (.internal (IntArithClight.clight1Int64ToIntFunction
        Contract.NatComparison.objectPointer lp64Identifiers))))
    (box : program.input.definitions.lookup lp64Identifiers.box =
      some (.function (.internal (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
        Tactic.Header.NatArithRun.lp64InitializationIds))))
    (big : program.input.definitions.lookup lp64Identifiers.bigInt64ToInt =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.IntArith.family.entry .int64ToInt).spec))) :
    ToIntSlice program kind where
  convert := ⟨nodup, EndToEnd.mem_of_lookup convert, by cases kind <;> decide +kernel⟩
  box := ⟨nodup, EndToEnd.mem_of_lookup box, by decide +kernel⟩
  big := ⟨nodup, EndToEnd.mem_of_lookup big, by decide +kernel⟩

/-- Nullary platform and compiler queries all receive a tagged unit. -/
def queries : List Contract.Entry :=
  Contract.platformBitsEntry :: (Source.Model.PlatformFlag.all.map Contract.Flag.entry ++
    Header.Inline.Constant.all.map Contract.BuildNumber.entry)

/-- The contracts of the external calls and of the conversion headers, besides those of the
registry. -/
def contracts : List Contract.Entry :=
  Contract.IntArith.family.entries ++ (negative.entries ++ (trailing.entries ++
    (Contract.Number.bigNats ++ (Contract.MixHash.entries ++ queries))))

/-- Runtime support for the external calls and both conversion headers: `contracts` and the
registry. -/
def entries : List Contract.Entry :=
  contracts ++ Contract.registry

/-- The dispatcher extended with the number table supplies any of its sublists. -/
private theorem includes {projectionIds : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram} {ghost : MpzGhost}
    {part : List Contract.Entry} (sub : ∀ ⦃item⦄, item ∈ part → item ∈ entries) :
    ContractLayer.IncludesOf part (EndToEnd.tableRuntime entries program ghost projectionIds) ghost :=
  (ContractLayer.includesOf_union entries _ ghost).mono sub

/-- A unit without the consuming constructor requires no count agreement. -/
def consumes (program : CheckedProgram) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier NumberOp.negSucc.symbol)
    ≠ none

/-- **The calls of the number table refine at every invariant of the calls that build a number.**
In every program that contains (`contains`) the definitions of a `unit` with distinct names that
passes the checks of the table, at every
runtime with the adapted `lean_is_scalar`, the contracts of the registry and those of the table, and
at every ghost of the route, whenever a call of a C function of `unit` is present, its definition and
dependencies produce a
simulation of the corresponding source operation. When `unit` defines the consuming constructor
the invariant also has the laws of a consuming call (`consumed`). The calls refine at every call
relation `R` within the closed calls over the primitives with the table. -/
theorem callsRefineAt {unit program : CheckedProgram}
    (contains : program.input.Contains unit.input) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (invariant : Tactic.Header.NatExternal.CallInvariant projectionIds ghost entry good)
    (consumed : consumes unit → Consumed good)
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (checks : Checks unit)
    (scalar : IsScalarRuntimeLayer.Includes runtime) (layer : ContractLayer.Includes runtime ghost)
    (tables : ContractLayer.IncludesOf contracts runtime ghost)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable NumberOp.table).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TableCallsRefineAt NumberOp.table good program runtime projectionIds P primitives
      directContext caller R (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives)
    callee parameters (by
      intro op
      cases op with
      | toInt kind => cases kind <;> exact ⟨_, _, rfl⟩
      | _ => exact ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => NumberOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .numbers callee nodup checks.external) closed ?_
  intro op identifier fn resolved member resultTyped args state final result step typed
  change op.Step args state final result at step
  have counters : ContractLayer.IncludesOf trailing.entries runtime ghost :=
    tables.mono fun _ found => List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ found))
  have query : ContractLayer.IncludesOf queries runtime ghost :=
    tables.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ found))))
  cases op with
  | toInt kind =>
    obtain rfl := Option.some.inj resolved.symm
    rcases checks.signed kind with absent | slice
    · cases absent.symm.trans (functionAt_of_mem nodup member)
    have run := toIntRun invariant (slice.within contains)
      (tables.mono fun _ found => List.mem_append_left _ found) step typed
    obtain ⟨_, rfl, -⟩ := step
    cases kind <;> exact run.fundefCallRunAt
  | negSucc =>
    obtain rfl := Option.some.inj resolved.symm
    have use : consumes unit := fun absent =>
      by cases absent.symm.trans (functionAt_of_mem nodup member)
    have run := negSuccRun (program := program) (parameterTypes := parameters .negSucc) invariant
      (consumed use)
      (tables.mono fun _ found => List.mem_append_right _ (List.mem_append_left _ found)) step typed
    obtain ⟨_, _, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | trailingZeros =>
    have run := trailingRun (domain := .int) (program := program)
      (parameterTypes := parameters .trailingZeros) invariant counters step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | natTrailingZeros =>
    have run := trailingRun (domain := .nat) (program := program)
      (parameterTypes := parameters .natTrailingZeros) invariant counters step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | ofNatLT w =>
    obtain rfl := Option.some.inj resolved.symm
    rcases checks.bounded w with absent | slice
    · cases absent.symm.trans (functionAt_of_mem nodup member)
    exact (Tactic.Header.OfNatLT.run (slice.within contains) scalar layer
      (fun wide => tables.mono fun _ found => by
        cases List.mem_singleton.mp found
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem (Contract.Number.mem_wideKinds wide))))))
      route.framed invariant.tie invariant.keeps step typed).fundefCallRunAt
  | mixHash w =>
    have run := mixHashRun (good := good) (program := program)
      (projectionIds := projectionIds) (parameterTypes := parameters (.mixHash w))
      (tables.mono fun _ found => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found))))) step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | platformBits =>
    have run := platformBitsRun (good := good) (program := program)
      (projectionIds := projectionIds) (parameterTypes := parameters .platformBits)
      (query.mono fun _ found => by
        cases List.mem_singleton.mp found
        exact List.mem_cons_self) step typed
    obtain ⟨rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | platformFlag q =>
    have run := platformFlagRun (good := good) (program := program)
      (projectionIds := projectionIds) (parameterTypes := parameters (.platformFlag q))
      (query.mono fun _ found => List.mem_cons_of_mem _ (List.mem_append_left _ found)) step typed
    obtain ⟨rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | constant q =>
    have run := constantRun (good := good) (program := program)
      (projectionIds := projectionIds) (parameterTypes := parameters (.constant q))
      (query.mono fun _ found => List.mem_cons_of_mem _ (List.mem_append_right _ found)) step typed
    obtain ⟨rfl, -⟩ := step
    exact run.fundefCallRunAt _ _

/-- The calls of the number table refine at its own tie over the dispatcher with its contracts:
`callsRefineAt` at the MPZ tie, with the counts of the big numbers when the program defines the
consuming constructor. -/
theorem calls {projectionIds : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (checks : Checks program)
    (ghost : MpzGhost) (entry : BlockAllocation) (route : ghost.Route entry) :
    EndToEnd.TableCallsAt .numbers (Tied (consumes program) ghost entry) program
      (EndToEnd.tableRuntime entries program ghost projectionIds) projectionIds P primitives := by
  letI := route
  intro R closed _ _
  exact callsRefineAt (.refl nodup) (Tied.natural (consumes program))
    (Tied.consumed route.framed) nodup checks
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program projectionIds).lift _).isScalar
    (includes fun _ member => List.mem_append_right _ member)
    (includes fun _ member => List.mem_append_left _ member) closed

end Tactic.Certify.Number

namespace EndToEnd


/-- The dispatcher with the contracts of the unary number table. -/
abbrev numberCallRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  tableRuntime Tactic.Certify.Number.entries program ghost

/-- A declaration accepted by the number route refines its closed source calls at
every ghost and initial block allocation of the MPZ route. -/
def NumberCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  TableModuleRefines .numbers Tactic.Certify.Number.entries
    (Tied (Tactic.Certify.Number.consumes program)) program [declaration]
    function declaration code

/-- A module containing only borrowed arguments uses the ordinary MPZ tie.
It needs no information about the reference counts in the heap. -/
def BorrowedNumbersRefine (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (ids : ProjectionHeaderClight.Identifiers := dispatcherIds) : Prop :=
  TableModuleRefines .numbers Tactic.Certify.Number.entries MpzTied program P
    function declaration code ids

/-- An absent `lean_int_neg_succ_of_nat` lookup discharges the count
invariant for the complete translation unit, including any local calls. -/
theorem borrowedNumbersRefine {program : CheckedProgram} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    {ids : ProjectionHeaderClight.Identifiers}
    (absent : functionAt program.input.definitions
      (LP64ClightContext.sourceIdentifier NumberOp.negSucc.symbol) = none)
    (proof : TableModuleRefines .numbers Tactic.Certify.Number.entries
      (Tied (Tactic.Certify.Number.consumes program)) program P function declaration code ids) :
    BorrowedNumbersRefine program P function declaration code ids := by
  have noCounts : Tied (Tactic.Certify.Number.consumes program) = MpzTied := by
    funext ghost entry a state m
    exact propext ⟨And.left, fun tie => ⟨tie, fun used => (used absent).elim⟩⟩
  rw [noCounts] at proof
  exact proof

/-- The validator profile for the number table at a ghost of the route. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.numberCall
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (numberCallRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.tableCall .numbers Tactic.Certify.Number.entries program globals ghost nodup

namespace Closing.Input

/-- The checked call table and the validated body close the single-declaration
refinement without hypotheses about the result of any concrete invocation. -/
theorem CalleeEntryReady.numberCallRefines {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (checks : Tactic.Certify.Number.Checks input.program)
    (outside : input.declaration.name ∉ NumberOp.all.map NumberOp.name)
    (bodyReady : ∀ ghost : MpzGhost,
      CalleeBodyReady input.programCertificate input.program
        (numberCallRuntime input.program ghost) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program (numberCallRuntime input.program ghost))
        input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    NumberCallRefines input.program input.function input.declaration input.code :=
  CalleeEntryReady.tableCallRefines .numbers Tactic.Certify.Number.entries
    (Tied (Tactic.Certify.Number.consumes input.program)) ready body
    (fun _ _ route => Tied.keeps _ route dispatcherIds)
    (Tactic.Certify.Number.calls nodup checks) outside bodyReady line

end Closing.Input
end EndToEnd

end CertiLean
