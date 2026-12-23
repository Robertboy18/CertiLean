/- Released under Apache 2.0 license as described in the file LICENSE. -/
import CertiLean.Runtime.Contract.CountedReadModule
import CertiLean.Runtime.Contract.PayloadHeaderDrops
import CertiLean.Tactic.Certify.ReadTie

/-! # Checked modules of external reads and owned releases -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Source.Model CertiLean.Tactic.Certify.ArrayCall

/-- A single kernel check for all declaration bodies and their parameter
names. External declarations have no body to certify in this module. -/
def readDropModuleCheckWith (funded shared : Bool) (P : List (Decl .impure)) (fuel : Nat) : Bool :=
  P.all fun d =>
    decide (d.params.toList.map (·.fvarId.name)).Nodup &&
    match d.value with
    | .code body => readDropBodyCheckWith funded shared P fuel d.params.toList body
    | .extern _ => false

/-- Check releases without assuming room for increments. -/
abbrev readDropModuleCheckAt := readDropModuleCheckWith false

/-- Extract the exact per-declaration facts used by the module proof. -/
theorem readDropModuleCheckWith.sound {funded shared : Bool} {P : List (Decl .impure)} {fuel : Nat}
    (checked : readDropModuleCheckWith funded shared P fuel = true) :
    ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup ∧
      ∀ body, d.value = .code body → readDropBodyCheckWith funded shared P fuel d.params.toList body = true := by
  simp only [readDropModuleCheckWith, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  intro d member
  refine ⟨(checked d member).1, ?_⟩
  intro body eq
  simpa only [eq] using (checked d member).2

/-- Recover the check without increment headroom. -/
theorem readDropModuleCheckAt.sound {shared : Bool} {P : List (Decl .impure)} {fuel : Nat}
    (checked : readDropModuleCheckAt shared P fuel = true) :
    ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup ∧
      ∀ body, d.value = .code body → readDropBodyCheckAt shared P fuel d.params.toList body = true :=
  readDropModuleCheckWith.sound (funded := false) checked

/-- The conservative module check counts both sides of each branch. -/
def readDropModuleCheck := readDropModuleCheckAt false

/-- Extract the per-body checks of the conservative analysis. -/
theorem readDropModuleCheck.sound {P : List (Decl .impure)} {fuel : Nat}
    (checked : readDropModuleCheck P fuel = true) :
    ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup ∧
      ∀ body, d.value = .code body → readDropBodyCheck P fuel d.params.toList body = true :=
  readDropModuleCheckAt.sound (shared := false) checked

/-- The read-only call contracts preserve the caller's invariant alongside
the scalar allocator headers. The headers are needed when a count reaches one. -/
def readDropTie (program : CheckedProgram)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (allocation : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  (good allocation s m ∧ PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation s m) ∧
    ReadTie (StringsDefined program) allocation s m

section

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
          true [] [] false true callee.code)

include keeps checkedProgramInput callees

/-- For a module whose declarations pass the read and drop check, each
terminating source run has a corresponding Clight call. The runtime must
implement the selected primitives and the tie must supply release headers. -/
theorem DropsKeeps.readDropModuleCallWith (funded shared : Bool)
    {fuel : Nat} (checked : readDropModuleCheckWith funded shared P fuel = true)
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (changes : definesOps (fun op => !keptOp op) program = false)
    (primitiveRuns : CallsRefineOn (readDropPreWith funded P) (WithCounts 0 (readDropTie program good)) program runtime
      projectionIds P functions prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : ArrayOp, functions op.name = none)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ args state entry result final,
      ParametersTyped d.params.toList args →
      readDropPreWith funded P d.name args state →
      bindParams (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) d.params.toList args
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) .empty entry code
        (.returned result final) →
      ClightCallRunAt (WithCounts 0 (readDropTie program good)) program runtime projectionIds function
        (GeneratedValueType · d.type) (nonvoidEntries d.params.toList args) state
        (Source.Model.leave state final) result := by
  have facts := readDropModuleCheckWith.sound checked
  have laws := ((keeps.and (PayloadHeaders.dropsKeeps
    (select := CertiLean.Runtime.Payload.ScalarOf) (counted := true) projectionIds
    fun _ _ _ _ => CertiLean.Runtime.Payload.ScalarOf.not_constructor)).and
      (ReadTie.dropsKeeps (reading := .strict) (StringsDefined program) projectionIds))
  have bodies := laws.readDropBodiesWith (primitives := prims.withPartialApply (GlobalInfo.ofDecls P))
    (fun h => h.1.2) rfl (fun _ _ _ _ h => h) checkedProgramInput callees funded shared
    (fun decl mem _ value => ⟨fuel, (facts decl mem).2 _ value⟩)
    (fun decl mem => (facts decl mem).1)
    (fun _ closed _ _ => ReadTie.arrayCallsRefineAt includes defines closed changes)
  refine EndToEnd.arrayModuleKnotRunOn primitiveRuns notExtern notArray bodies ?_ member value mapped
  intro decl mem fn found
  obtain ⟨callee, rfl, _, lookup, _⟩ := callees decl mem
  cases Option.some.inj (lookup.symm.trans found)
  exact callee.parameters_length

/-- Retain the original entry conditions when no increment budget is used. -/
theorem DropsKeeps.readDropModuleCallAt (shared : Bool)
    {fuel : Nat} (checked : readDropModuleCheckAt shared P fuel = true)
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (changes : definesOps (fun op => !keptOp op) program = false)
    (primitiveRuns : CallsRefineOn (readDropPre P) (WithCounts 0 (readDropTie program good)) program runtime
      projectionIds P functions prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : ArrayOp, functions op.name = none)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ args state entry result final,
      ParametersTyped d.params.toList args →
      readDropPre P d.name args state →
      bindParams (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) d.params.toList args
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) .empty entry code
        (.returned result final) →
      ClightCallRunAt (WithCounts 0 (readDropTie program good)) program runtime projectionIds function
        (GeneratedValueType · d.type) (nonvoidEntries d.params.toList args) state
        (Source.Model.leave state final) result :=
  keeps.readDropModuleCallWith checkedProgramInput callees false shared checked includes defines changes
    primitiveRuns notExtern notArray member value mapped

/-- Recover the module theorem for certificates with an occurrence budget. -/
theorem DropsKeeps.readDropModuleCall
    {fuel : Nat} (checked : readDropModuleCheck P fuel = true)
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (changes : definesOps (fun op => !keptOp op) program = false)
    (primitiveRuns : CallsRefineOn (readDropPre P) (WithCounts 0 (readDropTie program good)) program runtime
      projectionIds P functions prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : ArrayOp, functions op.name = none)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ args state entry result final,
      ParametersTyped d.params.toList args →
      readDropPre P d.name args state →
      bindParams (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) d.params.toList args
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model (prims.withArrayCalls.closeCalls P)) .empty entry code
        (.returned result final) →
      ClightCallRunAt (WithCounts 0 (readDropTie program good)) program runtime projectionIds function
        (GeneratedValueType · d.type) (nonvoidEntries d.params.toList args) state
        (Source.Model.leave state final) result :=
  keeps.readDropModuleCallAt checkedProgramInput callees false checked includes defines changes
    primitiveRuns notExtern notArray member value mapped

end

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- Both array profiles use the same runtime with different projection identifiers. -/
abbrev readDropRuntime (ids : ProjectionHeaderClight.Identifiers) (program : CheckedProgram)
    (ghost : MpzGhost) : Runtime.Interface :=
  let base := DataRuntime dispatcherBase program ids
  externalUnion base (ContractLayer.Call arrayEntries ghost base)

/-- Calls that read and release owned arguments require the selected roots
to be ready for release and the corresponding heap headers to be present. -/
def ReadDropCallRefinesWith (ids : ProjectionHeaderClight.Identifiers)
    (funded : Bool) (program : CheckedProgram) (function : Clight.Function)
    (d : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (ghost : MpzGhost) args state entry result final,
    ParametersTyped d.params.toList args →
    readDropPreWith funded [d] d.name args state →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [d]))
      d.params.toList args (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [d]))
      .empty entry code (.returned result final) →
    ClightCallRunAt (WithCounts 0 (readDropTie program (fun _ _ _ => True))) program
      (readDropRuntime ids program ghost) ids function (GeneratedValueType · d.type)
      (nonvoidEntries d.params.toList args) state (Source.Model.leave state final) result

/-- Read and release using only the ownership budget. -/
def ReadDropCallRefines := ReadDropCallRefinesWith dispatcherIds false

/-- Also require count headroom for increments before a release. -/
def ReadDropRoomCallRefines := ReadDropCallRefinesWith dispatcherIds true

/-- Read and release under the generated projection helpers. -/
def HeaderReadDropCallRefines :=
  ReadDropCallRefinesWith Program.GeneratedMainInlineHeader.identifiers.projection true

namespace Closing.Input

section

variable {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (ids : ProjectionHeaderClight.Identifiers)
    (bodyReady : ∀ ghost : MpzGhost,
      CalleeBodyReadyWith input.programCertificate input.program (readDropRuntime ids input.program ghost)
        ids [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program (readDropRuntime ids input.program ghost))
        true [] [] false true input.code)

include ready body externals notArray bodyReady

/-- Close the singleton module. Primitives cannot call a mapped definition
because the declaration name lies outside the primitive table. -/
theorem CalleeEntryReady.readDropCallRefinesWith (funded shared : Bool)
    (fuel : Nat) (checked : readDropModuleCheckWith funded shared [input.declaration] fuel = true)
    (changes : definesOps (fun op => !keptOp op) input.program = false) :
    ReadDropCallRefinesWith ids funded input.program input.function input.declaration input.code := by
  intro ghost
  have laws : DropsKeeps ids (fun _ _ _ => True) := by
    constructor
    · exact .trivial _
    all_goals repeat intro
    all_goals trivial
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  refine laws.readDropModuleCallWith (certified := input.programCertificate) rfl
    (List.forall_mem_singleton.mpr
      ⟨ready.callee body input.program (readDropRuntime ids input.program ghost), rfl, rfl, own,
        bodyReady ghost⟩) funded shared checked (ContractLayer.includesOf_union arrayEntries _ ghost)
    externals.defines changes (CallsRefineAt.on ?_) ready.undeclared
    (ready.functions_unmapped notArray).2 (List.mem_singleton_self _) ready.value own
  intro name _ _ _ _ call _ called
  rw [(ready.functions_unmapped notArray).1 name (Source.Model.Prim.mem_primNames call.2)] at called
  cases called

end

section

variable {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady : ∀ ghost : MpzGhost,
      CalleeBodyReadyWith input.programCertificate input.program (arrayRuntime input.program ghost)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
        true [] [] false true input.code)

include ready body externals notArray bodyReady

/-- Specialize the singleton proof to calls without an increment budget. -/
theorem CalleeEntryReady.readDropCallRefinesAt (shared : Bool)
    (fuel : Nat) (checked : readDropModuleCheckAt shared [input.declaration] fuel = true)
    (changes : definesOps (fun op => !keptOp op) input.program = false) :
    ReadDropCallRefines input.program input.function input.declaration input.code :=
  ready.readDropCallRefinesWith body externals notArray dispatcherIds bodyReady false shared fuel checked changes

/-- The original singleton theorem uses one root per occurrence. -/
theorem CalleeEntryReady.readDropCallRefines
    (fuel : Nat) (checked : readDropModuleCheck [input.declaration] fuel = true)
    (changes : definesOps (fun op => !keptOp op) input.program = false) :
    ReadDropCallRefines input.program input.function input.declaration input.code :=
  ready.readDropCallRefinesAt body externals notArray bodyReady false fuel checked changes

end

end Closing.Input
end CertiLean.EndToEnd
