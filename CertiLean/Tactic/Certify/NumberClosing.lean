/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.TableClosing
import CertiLean.Tactic.Header.Int64Route
import CertiLean.Tactic.Header.NumberExternal
import CertiLean.Tactic.Header.OfNatLT

/-!
# Closing calls of number operations

The signed and unsigned conversions check their Clight bodies and helper
definitions. The consuming constructor and trailing-zero count check their
external signatures and use the allocation rules of integer arithmetic. The
two hash functions check their external signatures and touch no memory.
-/

namespace CertiLean

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (NumberOp)
open CertiLean.Tactic.Header.NumberExternal
open Contract.Number (negative trailing)
open CertiLean.Tactic.Header.IntArithRun (lp64Identifiers)

namespace Tactic.Certify.Number

/-- The LP64 identifiers that the lowering selects for the 64-bit conversion. -/
def ids : OfNatClight.Identifiers :=
  OfNatClight.identifiersOf .uint64 (UIntHeaderClight.identifierOf LP64ClightContext.context)

/-- The C callee for each source operation, including the shared unsigned header. -/
def callee : NumberOp → Clight.Fundef
  | .ofNatLT => .internal
      (OfNatClight.clight1OfNatFunction .uint64 Contract.NatComparison.objectPointer ids)
  | .toInt => .internal int64Function
  | .negSucc => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (negative.entry ()).spec
  | .trailingZeros => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (trailing.entry ()).spec
  | .mixHash w => RuntimeHeaderClight.externalFundef LP64ClightContext.context
      (Contract.MixHash.entry w).spec

/-- The C arguments are machine words or one Lean object. -/
def parameters : NumberOp → List Clight.CType
  | .toInt => [ScalarClight.uint64Type]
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
    | .ofNatLT => Tactic.Header.OfNatLT.Slice program ids
    | .toInt => Int64Slice program
    | _ => True

/-- The compact definition checks for the operations. -/
structure Checks (program : CheckedProgram) : Prop where
  external : Externals program
  ofNatLT : Checked program .ofNatLT
  toInt : Checked program .toInt

/-- The unsigned conversion's slice follows from the helper lookups and
distinct definition names. -/
theorem of_lookups {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalar : program.input.definitions.lookup ids.isScalar =
      some (.function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)))
    (unbox : program.input.definitions.lookup ids.unbox =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        Contract.unboxEntry.spec)))
    (big : program.input.definitions.lookup ids.big =
      some (.function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        Contract.Number.bigNat.spec))) :
    Tactic.Header.OfNatLT.Slice program ids where
  namesNodup := nodup
  isScalarMember := EndToEnd.mem_of_lookup scalar
  unboxMember := EndToEnd.mem_of_lookup unbox
  isScalar_not_mem := by decide +kernel
  unbox_not_mem := by decide +kernel
  bigMember := EndToEnd.mem_of_lookup big
  big_not_mem := by decide +kernel

/-- The signed conversion calls the shared signed header, which calls
`lean_box` or the existing signed MPZ allocator. -/
theorem int64_of_lookups {program : CheckedProgram}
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
    Int64Slice program where
  convert := ⟨nodup, EndToEnd.mem_of_lookup convert, by decide +kernel⟩
  box := ⟨nodup, EndToEnd.mem_of_lookup box, by decide +kernel⟩
  big := ⟨nodup, EndToEnd.mem_of_lookup big, by decide +kernel⟩

/-- Runtime support for the external calls and both conversion headers. -/
def entries : List Contract.Entry :=
  Contract.IntArith.family.entries ++ negative.entries ++ trailing.entries ++
    (Contract.Number.bigNat :: (Contract.registry ++ Contract.MixHash.entries))

/-- The dispatcher extended with the number table supplies any of its sublists. -/
private theorem includes {projectionIds : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram} {ghost : MpzGhost}
    {part : List Contract.Entry} (sub : ∀ ⦃item⦄, item ∈ part → item ∈ entries) :
    ContractLayer.IncludesOf part (EndToEnd.tableRuntime entries program ghost projectionIds) ghost := by
  have full : ContractLayer.IncludesOf entries (EndToEnd.tableRuntime entries program ghost projectionIds) ghost :=
    ⟨by
      intro _ _ _ _ _ _ call
      cases call with
      | entry member eq trace rule => exact Or.inr (.entry member eq trace rule)⟩
  exact full.mono sub

/-- A unit without the consuming constructor requires no count agreement. -/
def consumes (program : CheckedProgram) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier NumberOp.negSucc.symbol)
    ≠ none

/-- Whenever a call is present, its definition and dependencies produce a
simulation of the corresponding source operation at the MPZ tie. -/
theorem calls {projectionIds : ProjectionHeaderClight.Identifiers}
    {program : CheckedProgram} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (checks : Checks program)
    (ghost : MpzGhost) (entry : BlockAllocation) (route : ghost.Route entry) :
    EndToEnd.TableCallsAt .numbers (Tied (consumes program) ghost entry) program
      (EndToEnd.tableRuntime entries program ghost projectionIds) projectionIds P primitives := by
  let runtime := EndToEnd.tableRuntime entries program ghost projectionIds
  letI := route
  have signedCalls : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
    includes fun _ member => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ member))
  have negativeCalls : ContractLayer.IncludesOf negative.entries runtime ghost :=
    includes fun _ member => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ member))
  have zeroCalls : ContractLayer.IncludesOf trailing.entries runtime ghost :=
    includes fun _ member => List.mem_append_left _ (List.mem_append_right _ member)
  have unbox : ContractLayer.Includes runtime ghost :=
    includes fun _ member => List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ member))
  have hashes : ContractLayer.IncludesOf Contract.MixHash.entries runtime ghost :=
    includes fun _ member => List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ member))
  have big : ContractLayer.IncludesOf [Contract.Number.bigNat] runtime ghost :=
    includes fun _ member => List.mem_append_right _ (List.mem_cons.mpr
      (.inl (List.mem_singleton.mp member)))
  have scalar : IsScalarRuntimeLayer.Includes runtime :=
    ((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase program projectionIds).lift _).isScalar
  intro R closed direct caller
  refine TableCallsRefineAt.of_runs (T := NumberOp.table) (q := primitives)
    callee parameters (by intro op; cases op <;> exact ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => NumberOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .numbers callee nodup checks.external) closed ?_
  intro op identifier fn resolved member resultTyped args state final result step typed
  change op.Step args state final result at step
  cases op with
  | toInt =>
    obtain rfl := Option.some.inj resolved.symm
    rcases checks.toInt with absent | slice
    · cases absent.symm.trans (functionAt_of_mem nodup member)
    have run := toIntRun (consumes := consumes program) (entry := entry)
      (projectionIds := projectionIds) slice signedCalls step typed
    obtain ⟨_, rfl, -⟩ := step
    exact run.fundefCallRunAt
  | negSucc =>
    obtain rfl := Option.some.inj resolved.symm
    have use : consumes program := fun absent =>
      by cases absent.symm.trans (functionAt_of_mem nodup member)
    have run := negSuccRun (program := program) (entry := entry)
      (projectionIds := projectionIds) (parameterTypes := parameters .negSucc)
      use negativeCalls step typed
    obtain ⟨_, _, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | trailingZeros =>
    have run := trailingRun (consumes := consumes program) (program := program) (entry := entry)
      (projectionIds := projectionIds) (parameterTypes := parameters .trailingZeros)
      zeroCalls step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _
  | ofNatLT =>
    obtain rfl := Option.some.inj resolved.symm
    rcases checks.ofNatLT with absent | slice
    · cases absent.symm.trans (functionAt_of_mem nodup member)
    exact (Tactic.Header.OfNatLT.run slice scalar unbox big route.framed
      (fun _ _ _ tied => tied.1) (Tied.keeps (consumes program) route projectionIds)
      step typed).fundefCallRunAt
  | mixHash w =>
    have run := mixHashRun (good := Tied (consumes program) ghost entry) (program := program)
      (projectionIds := projectionIds) (parameterTypes := parameters (.mixHash w))
      hashes step typed
    obtain ⟨_, _, rfl, -⟩ := step
    exact run.fundefCallRunAt _ _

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
