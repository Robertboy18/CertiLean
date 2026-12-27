/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Contains
public import CertiLean.EndToEnd.DefinedHeader.Transport
public import CertiLean.EndToEnd.Evaluation.Globals
public import CertiLean.EndToEnd.Fragment
public import CertiLean.EndToEnd.InitialMemory
public import CertiLean.EndToEnd.ParameterEntry
public import CertiLean.Simulation.Concrete.Root.Section

/-!
# The closing theorem for return, straight-line and cases bodies

A `Closing.Input` is one emitted function of a checked run of the pipeline:
a recording, the evaluation of the pipeline on it under
`Config.lp64With inlineClosure` (`Config.lp64`, or `Config.lp64` with the
inline-closure header when `inlineClosure` holds) with the facts of every
stage and the checks `evaluate` does not compute, and the position of the
function among the evaluated definitions. It determines the
assembled program `input.program`, the impure declaration
`input.declaration` the function is emitted from, its body `input.code`, its
parameters `input.parameters`, and the Clight function `input.function`.

`input.check fragment` is a `Bool` computed from that data. It holds when the
body is in `fragment` in the emitter context of the declaration and passes
`lexicalCheckBody` from the parameters, which implies `lexicalCheck` with the
constructor tags `bodyGlobals` of the body, the declaration is an active code declaration whose C
definition unpacks no parameter before `_start`, every parameter has one of
the scalar rows (`ScalarRow`) in its type and is lowered to the C parameter of the
same position (`parametersReady`), the body is emitted and lowered from the
parameter lowering state, and the C names of the function and of the local
table are distinct. The kernel decides it; `of_check` turns it into the
facts `Ready`.

`refines` is the closing theorem: under `Ready`, the Clight function of the
declaration refines its body over `clightModel input.program runtime`, in the
sense of `Refines`, for every primitive set that meets the contract of the
fragment. `returns` derives `Returns` from it and a run of the body under
`literalPrimitives` computed by `run`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace Closing

/--
The names of the header declarations that the lowered definitions of a `Closing.Input` may define:
`lean_dec`, which `lean.h` defines `static inline` and the header of `Config.lp64WithFacts`
declares as an external (the decrement of the ofBitVec unit `OfNatClight.ofBitVecUnit`).
-/
def definableHeaderNames : List String :=
  ["lean_dec"]

/--
The header of the C file of an evaluation: the header of `Config.lp64WithFacts inlineClosure`
without the external declarations that the lowered definitions define when `filtered`, the header
itself otherwise.
-/
noncomputable def fileHeader (evaluation : Evaluation) (inlineClosure filtered : Bool) :
    Program.HeaderBoundary :=
  bif filtered then
    (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions
  else (Config.lp64WithFacts inlineClosure).header

/-- `fileHeader` is the filtered header in both cases, when an unfiltered header is its own
filtered header (`kept`). -/
theorem fileHeader_eq {evaluation : Evaluation} {inlineClosure filtered : Bool}
    (kept : filtered = false →
      (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions =
        (Config.lp64WithFacts inlineClosure).header) :
    (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions =
      fileHeader evaluation inlineClosure filtered := by
  unfold fileHeader
  cases filtered with
  | false => exact kept rfl
  | true => rfl

/-- **The C file of an evaluation**, assembled with the CompCert helpers and its header
(`fileHeader`). -/
noncomputable def file (evaluation : Evaluation) (inlineClosure filtered : Bool) :
    Clight.ProgramInput :=
  Program.assembled (Config.lp64WithFacts inlineClosure).helpers
    (fileHeader evaluation inlineClosure filtered) evaluation.lowered
    (Evaluation.Valid.strings evaluation) Config.lp64.main

/-- The C file of an evaluation whose checks hold contains itself: its names are distinct. -/
theorem file_contains_self {recording : Recording} {evaluation : Evaluation}
    {inlineClosure filtered : Bool}
    (valid : evaluation.Valid (Config.lp64With inlineClosure) recording)
    (checks : evaluation.DefinedChecks (Config.lp64WithFacts inlineClosure) recording)
    (kept : filtered = false →
      (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions =
        (Config.lp64WithFacts inlineClosure).header) :
    (file evaluation inlineClosure filtered).Contains (file evaluation inlineClosure filtered) :=
  .refl (valid.definedCertificate (Config.lp64WithFacts inlineClosure) checks
    (fileHeader_eq kept)).definitionNamesNodup

/-- **The C file of an evaluation whose checks hold has an initial memory**: by
`Config.lp64WithFacts_initialMemory_exists` when it is not `filtered`, and otherwise (at the
Clight1 header, `clight1`) as every definition of its header is one of the header of
`Config.lp64WithFacts`, which is initializer-ready (`Clight1.RuntimeHeader.build_initializersReady`). -/
theorem file_initialMemory_exists {recording : Recording} {evaluation : Evaluation}
    {inlineClosure filtered : Bool}
    (valid : evaluation.Valid (Config.lp64With inlineClosure) recording)
    (checks : evaluation.DefinedChecks (Config.lp64WithFacts inlineClosure) recording)
    (kept : filtered = false →
      (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions =
        (Config.lp64WithFacts inlineClosure).header)
    (clight1 : filtered = true → inlineClosure = false) :
    ∃ memory, Global.initialMemory (file evaluation inlineClosure filtered) = some memory := by
  cases filtered with
  | false =>
      exact Config.lp64WithFacts_initialMemory_exists inlineClosure
        (valid.definedCertificate (Config.lp64WithFacts inlineClosure) checks (kept rfl))
  | true =>
      have built : Clight1.RuntimeHeader.build LP64ClightContext.context [] =
          .ok (Config.lp64WithFacts inlineClosure).header := by
        rw [clight1 rfl]
        exact (Config.lp64WithFacts false).header_eq
      have certificate := valid.definedCertificate (Config.lp64WithFacts inlineClosure) checks
        (fileHeader_eq (filtered := true) nofun)
      exact Global.initialMemory_exists _ <|
        Global.assemble_initialMemoryReady_of_context LP64ClightContext.context _
          _ evaluation.lowered (Evaluation.Valid.strings evaluation) Config.lp64.main _
          valid.stages.lower_eq
          (fun entry member => Clight1.RuntimeHeader.build_initializersReady _ _ _ _ built entry
            (List.mem_filter.mp member).1)
          Global.lp64ClightContext_initializersAligned
          (valid.definedCertificate (Config.lp64WithFacts inlineClosure) checks
            (fileHeader_eq (filtered := true) nofun)).assemble_eq

/--
One emitted function of a checked run of the pipeline: the recording
`recording`, the evaluation `evaluation` of the pipeline on it under
`Config.lp64With inlineClosure`, the facts of every stage of that evaluation,
the checks of it that `evaluate` does not compute against the header of
`Config.lp64WithFacts inlineClosure` without the external declarations that the lowered
definitions define (`Evaluation.DefinedChecks`), the flag `filtered` that chooses the header of the
program (`Input.header`: that filtered header when `filtered`, the header itself otherwise, which
`kept` says is the filtered header; a `filtered` input is evaluated with the Clight1 header,
`clight1`), the check `definable` that the lowered definitions define no header declaration outside
`definableHeaderNames`, and the position `index` of the function in `evaluation.definitions`.

The input also has the program that the function runs in: `whole`, a program that contains the
assembled C file (`contains`) and has an initial memory (`starts`; CompCert gives no execution to a
program without one). The constructors take the C file itself. `Input.within` puts an input into
any other such program, so that a theorem about every input holds in every program that contains
the C file.

The input of an evaluation whose `Evaluation.Checks` hold (`Input.ofChecks`) is not `filtered`:
its header is the header of `Config.lp64WithFacts inlineClosure` itself, by definition.
-/
structure Input where
  recording : Recording
  evaluation : Evaluation
  inlineClosure : Bool
  valid : evaluation.Valid (Config.lp64With inlineClosure) recording
  checks : evaluation.DefinedChecks (Config.lp64WithFacts inlineClosure) recording
  filtered : Bool
  kept : filtered = false →
    (Config.lp64WithFacts inlineClosure).header.withoutDefined evaluation.lowered.definitions =
      (Config.lp64WithFacts inlineClosure).header
  clight1 : filtered = true → inlineClosure = false
  definable :
    (Config.lp64WithFacts inlineClosure).header.definesOnly LP64ClightContext.context
      evaluation.lowered.definitions definableHeaderNames = true
  index : Nat
  index_lt : index < evaluation.definitions.length
  whole : Clight.ProgramInput
  contains : whole.Contains (file evaluation inlineClosure filtered)
  starts : ∃ memory, Global.initialMemory whole = some memory

/--
The input of the function at `index` of an evaluation whose `Evaluation.Checks` hold against the
header of `Config.lp64WithFacts inlineClosure`: it is not `filtered`, so its header is that header,
its own filtered header (`Evaluation.Checks.withoutDefined_eq`), and its lowered definitions define
no header declaration (`Evaluation.Checks.definesOnly`). Its program is the C file.
-/
noncomputable def Input.ofChecks (recording : Recording) (evaluation : Evaluation) (inlineClosure : Bool)
    (valid : evaluation.Valid (Config.lp64With inlineClosure) recording)
    (checks : evaluation.Checks (Config.lp64WithFacts inlineClosure) recording) (index : Nat)
    (index_lt : index < evaluation.definitions.length) : Input where
  recording := recording
  evaluation := evaluation
  inlineClosure := inlineClosure
  valid := valid
  checks := checks.defined
  filtered := false
  kept _ := checks.withoutDefined_eq
  clight1 := Bool.noConfusion
  definable := checks.definesOnly _ _
  index := index
  index_lt := index_lt
  whole := file evaluation inlineClosure false
  contains := file_contains_self valid checks.defined fun _ => checks.withoutDefined_eq
  starts := file_initialMemory_exists valid checks.defined (fun _ => checks.withoutDefined_eq)
    Bool.noConfusion

/-- Two lists related elementwise have the same length. -/
theorem forall₂_length {α β : Type _} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ tail => congrArg (· + 1) (forall₂_length tail)

/-! ## The numbers of strings -/

/--
The number with the base-256 digits `bytes`, the first byte the least significant, below a
leading digit 1.
-/
def bytesNat : List UInt8 → Nat
  | [] => 1
  | byte :: bytes => bytesNat bytes * 256 + byte.toNat

/-- The number `bytesNat` of the UTF-8 bytes of a string. -/
def stringNat (string : String) : Nat :=
  bytesNat string.toByteArray.data.toList

namespace Input

variable (input : Input)

/-- The function section of the recording. -/
def resolved : Resolve.FunctionSection :=
  input.valid.section

/-- The pinned target and closure-arity limit of the recording. -/
abbrev runtime : Resolve.RuntimeBoundary :=
  input.recording.runtime

/-- The evaluation of the function. -/
def functionEvaluation : FunctionEvaluation :=
  input.evaluation.definitions[input.index]'input.index_lt

/-- The impure declaration the function is emitted from. -/
def declaration : Decl .impure :=
  input.functionEvaluation.declaration

/-- The C definition the emitter produces for the declaration. -/
def definition : Surface.FunctionDefinition :=
  input.functionEvaluation.definition

/-- The string table the Clight lowering of the definition starts from. -/
def stringTable : ToClight.StringTable :=
  input.functionEvaluation.stringTable

/-- The checked Clight lowering of the definition. -/
def lowered : ToClight.LoweredFunction :=
  input.functionEvaluation.lowered

/-- The Clight function of the declaration. -/
def function : Clight.Function :=
  input.lowered.function

/-- The CompCert identifier of the C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier input.definition.name

/-- The parameters of the declaration. -/
def parameters : List (Param .impure) :=
  input.declaration.params.toList

/-- The body of the declaration, or `unreach` for an external declaration. -/
def code : Code .impure :=
  match input.declaration.value with
  | .code code => code
  | .extern _ => .unreach default

/-- The emitter context inside the declaration. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (input.resolved.context input.runtime) input.declaration

/--
The header of the program of the input: the header of `Config.lp64WithFacts input.inlineClosure`
without the external declarations that the lowered definitions define when `input.filtered`, the
header itself otherwise.
-/
noncomputable def header : Program.HeaderBoundary :=
  fileHeader input.evaluation input.inlineClosure input.filtered

/-- The header of the input is the filtered header of `Config.lp64WithFacts input.inlineClosure`. -/
theorem header_eq :
    (Config.lp64WithFacts input.inlineClosure).header.withoutDefined
        input.evaluation.lowered.definitions =
      input.header :=
  fileHeader_eq input.kept

/-- The header of an input that is not `filtered` is the header of
`Config.lp64WithFacts input.inlineClosure`. -/
theorem header_of_unfiltered (unfiltered : input.filtered = false) :
    input.header = (Config.lp64WithFacts input.inlineClosure).header := by
  unfold header fileHeader
  rw [unfiltered]
  rfl

/-- An input evaluated with the inline-closure header is not `filtered` (`clight1`). -/
theorem unfiltered_of_inline (inline : input.inlineClosure = true) : input.filtered = false := by
  cases filtered : input.filtered with
  | false => rfl
  | true => cases inline.symm.trans (input.clight1 filtered)

/-- Every definition of the header of `Config.lp64WithFacts input.inlineClosure` at the identifier
of a name outside `definableHeaderNames` is a definition of `input.header`
(`HeaderBoundary.keeps_of_definesOnly` at `input.definable`). -/
theorem mem_header {name : String} {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (fresh : name ∉ definableHeaderNames)
    (resolved : LP64ClightContext.context.identifier name = some identifier)
    (member :
      (identifier, definition) ∈ (Config.lp64WithFacts input.inlineClosure).header.definitions) :
    (identifier, definition) ∈ input.header.definitions := by
  rw [← input.header_eq]
  exact Program.HeaderBoundary.mem_withoutDefined_of_keeps
    (Program.HeaderBoundary.keeps_of_definesOnly LP64ClightContext.sourceIdentifiersInjective
      input.definable fresh) resolved member

/-- Every definition of `input.header` is a definition of the header of
`Config.lp64WithFacts input.inlineClosure`. -/
theorem mem_of_mem_header {entry : Clight.Ident × Clight.GlobDef}
    (member : entry ∈ input.header.definitions) :
    entry ∈ (Config.lp64WithFacts input.inlineClosure).header.definitions := by
  rw [← input.header_eq] at member
  exact (List.mem_filter.mp member).1

/-- The assembled C file of the input (`file`), a part of its program. -/
noncomputable def file : Clight.ProgramInput :=
  Closing.file input.evaluation input.inlineClosure input.filtered

/-- **The input in another program** `whole` that contains the program of the input and has an
initial memory. The function, its declaration, its body and the C file are the same. -/
def within (whole : Clight.ProgramInput) (contains : whole.Contains input.whole)
    (starts : ∃ memory, Global.initialMemory whole = some memory) : Input :=
  { input with whole := whole, contains := contains.trans input.contains, starts := starts }

/--
The complete-program certificate of the C file of the recording against `input.header`
(`Evaluation.Valid.definedCertificate`) in the program of the input: its file is
`Program.assembled` of the helpers, `input.header` and the lowered definitions.
-/
noncomputable def programCertificate :
    Program.Certificate input.recording.moduleName input.recording.declarationNames
      (input.evaluation.output input.recording) input.resolved input.runtime
      LP64ClightContext.context input.header Config.lp64.main :=
  { input.valid.definedCertificate (Config.lp64WithFacts input.inlineClosure) input.checks
      input.header_eq with
    program := input.whole
    own := Program.isModuleInitializer
    ordinary := Program.isModuleInitializer_eq_false
    links := input.contains.toLinksInto
    keepsHeader := fun _ member => input.contains.runtime _
      (List.mem_append_left _ (List.mem_append_right _ member))
      (.header input.inlineClosure (input.mem_of_mem_header member)) }

/-- The program of the input with the checked composite environment of the header. -/
noncomputable def program : CheckedProgram where
  input := input.whole
  composites := (Config.lp64WithFacts input.inlineClosure).composites
  compositeCheck := by
    show buildCompositeEnvironment input.programCertificate.program.compositeTypes = _
    rw [input.programCertificate.compositeTypes_eq, ← input.header_eq]
    exact (Config.lp64WithFacts input.inlineClosure).composites_eq

/-- The program of an input has an initial memory. -/
theorem initialMemory_exists :
    ∃ memory, Global.initialMemory input.program.input = some memory :=
  input.starts

/-- Every lowered definition of the evaluation that is neither the declaration of a function or
constant of another file nor the initializer of the module (`Kept`) is a definition of
`input.program`. -/
theorem mem_program {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ input.evaluation.lowered.definitions) (kept : Kept definition) :
    definition ∈ input.program.input.definitions :=
  input.contains.mem (Program.mem_assembled_of_mem_lowered member) kept

/-- The selected declaration is one of the internalized declarations of the resolved section. -/
theorem declaration_mem :
    input.declaration ∈ input.resolved.internalized.declarations.toList :=
  (input.valid.stages.definitions_emitted _ (List.getElem_mem input.index_lt)).1

/-- The emitter produces `input.definition` for the selected declaration. -/
theorem definition_eq :
    Direct.emitFunctionDefinition (input.resolved.context input.runtime) input.declaration =
      .ok (some input.definition) :=
  (input.valid.stages.definitions_emitted _ (List.getElem_mem input.index_lt)).2.1

/-- The Clight lowering of `input.definition` over the LP64 context is `input.lowered`. -/
theorem lowered_eq :
    ToClight.lowerFunction LP64ClightContext.context input.definition input.stringTable =
      .ok input.lowered :=
  (input.valid.stages.definitions_emitted _ (List.getElem_mem input.index_lt)).2.2

/-- The function of an input does not initialize a module: no emitted function does
(`not_initializesModule`). -/
theorem function_ordinary : Program.isModuleInitializer input.function = false :=
  Program.isModuleInitializer_eq_false (not_initializesModule input.definition_eq) input.lowered_eq

/-- An internal function of the lowered file at `identifier` that initializes no module is a
definition of the program, for example a function of `lean.h` whose body the lowered file takes from
`UIntHeaderClight.definitions` (`ToClight.headerBodies`). -/
theorem lowered_function_mem {identifier : Clight.Ident} {function : Clight.Function}
    (lookup :
      input.evaluation.lowered.definitions.lookup identifier =
        some (.function (.internal function)))
    (ordinary : Program.isModuleInitializer function = false) :
    (identifier, .function (.internal function)) ∈ input.program.input.definitions :=
  input.mem_program (mem_of_lookup lookup) (.internal ordinary)

/-- The lowered file defines `input.identifier` as the function when it is found there. -/
theorem function_mem
    (lookup :
      input.evaluation.lowered.definitions.lookup input.identifier =
        some (.function (.internal input.function))) :
    (input.identifier, .function (.internal input.function)) ∈
      input.program.input.definitions :=
  input.lowered_function_mem lookup input.function_ordinary

/-! ## The check -/

/-- Whether the declaration has a body. -/
def isCode : Bool :=
  match input.declaration.value with
  | .code _ => true
  | .extern _ => false

/-- Whether the C definition unpacks no parameter before `_start`. -/
def unpackCheck (info : Direct.FunctionInfo) : Bool :=
  match ConstructorCorrespondence.emitDefinitionUnpack input.directContext
      (input.declaration.params.size > input.directContext.closureMaxArgs && info.boxedName)
      input.declaration with
  | .ok [] => true
  | _ => false

/--
Whether the declaration is a function of the emitter context that is neither
an initializer nor a simple ground constant, and its C definition unpacks no
parameter.
-/
def functionCheck : Bool :=
  match Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name with
  | .ok info =>
      !(info.hasInitAttribute || info.declarationMode = .simpleGround) &&
        input.unpackCheck info
  | .error _ => false

/-- Whether the body is emitted and its emission lowered from `parameterState`. -/
def bodyCheck (parameterState : ToClight.State) : Bool :=
  match Direct.emitCode input.directContext input.code with
  | .ok body =>
      match (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState with
      | .ok _ => true
      | .error _ => false
  | .error _ => false

/--
Whether the parameters lower, each parameter is ready for the C parameter of
its position (`parametersReady`), the lowering identifiers agree with the
LP64 identifier map, and the body is emitted and lowered.
-/
def entryCheck : Bool :=
  match (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
      { stringTable := input.stringTable } with
  | .ok (_, parameterState) =>
      parametersReady input.directContext parameterState.locals input.parameters
          input.function.parameters &&
        identifiersAgree parameterState && input.bodyCheck parameterState
  | .error _ => false

/--
Whether the parameters and variables of the Clight function have distinct names: their
numbers `Clight.Positive.toNat` pass `natNodupCheck`.
-/
def namesCheck : Bool :=
  natNodupCheck ((((input.function.parameters ++ input.function.variables).map Prod.fst)).map
    Clight.Positive.toNat)

/--
Whether the local table gives distinct locals distinct C names: their numbers `stringNat`
pass `natNodupCheck`.
-/
def localNamesCheck : Bool :=
  natNodupCheck (((localCNames input.resolved.internalized.locals).map Prod.snd).map stringNat)

/-- Whether no parameter has the void type. The heads of the types are compared by UTF-8 bytes
(`Utf8.Expr.bytesIsVoid`). -/
def nonvoidCheck : Bool :=
  input.parameters.all fun parameter => !Utf8.Expr.bytesIsVoid parameter.type

variable {input} in
/-- `nonvoidCheck` is sound: no parameter of the declaration has the void type. -/
theorem nonvoid_of_nonvoidCheck (checked : input.nonvoidCheck = true) :
    ∀ parameter ∈ input.parameters, parameter.type.isVoid = false := fun parameter member => by
  have passed := List.all_eq_true.mp checked parameter member
  rw [Utf8.Expr.bytesIsVoid_eq] at passed
  simpa using passed

/-- The readiness check of the closing theorem for the fragment `fragment`. -/
def check (fragment : Fragment) : Bool :=
  input.isCode && fragment.accepts input.directContext input.code &&
    lexicalCheckBody input.code (input.parameters.map (·.fvarId)) input.code &&
    input.functionCheck && input.entryCheck && input.namesCheck && input.localNamesCheck

/--
The facts `refines` needs about the emitted function, for the fragment
`fragment`: the declaration has the body `input.code`, which is in
`fragment` in the emitter context `input.directContext`, binds no variable
twice, and whose `cases` blocks inspect bound variables and meet the tag
conditions of `CasesReady` with the tags `bodyGlobals input.code`; it is an active function whose C
definition unpacks no parameter; the parameters lower to a lowering state in
which each parameter is ready for its C parameter and whose identifiers agree
with the LP64 map, and from which the emitted body lowers; and the C names
of the function and of the local table are distinct.
-/
structure Ready (fragment : Fragment) : Prop where
  value : input.declaration.value = .code input.code
  accepts : fragment.accepts input.directContext input.code = true
  lexical :
    lexicalCheck (bodyGlobals input.code) (input.parameters.map (·.fvarId)) input.code = true
  function :
    ∃ info,
      Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name =
          .ok info ∧
        ¬(info.hasInitAttribute || info.declarationMode = .simpleGround) ∧
        ConstructorCorrespondence.emitDefinitionUnpack input.directContext
            (input.declaration.params.size > input.directContext.closureMaxArgs &&
              info.boxedName)
            input.declaration =
          .ok []
  entry :
    ∃ parameters parameterState,
      (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
          { stringTable := input.stringTable } =
        .ok (parameters, parameterState) ∧
      List.Forall₂ (ParameterReady input.directContext parameterState.locals)
        input.parameters input.function.parameters ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState)
  namesNodup : ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup
  localNamesNodup : ((localCNames input.resolved.internalized.locals).map Prod.snd).Nodup

/-- When `isCode` accepts the input, the declaration's value is the code `input.code`. -/
theorem value_of_isCode (checked : input.isCode = true) :
    input.declaration.value = .code input.code := by
  unfold isCode at checked
  unfold code
  split at checked
  · next code found => rw [found]
  · cases checked

/-- When `functionCheck` accepts the input, `Direct.requireFunction` finds the function information, the
function is neither an `[init]` declaration nor a simple ground declaration, and the definition's
parameter unpacking emits no statement. -/
theorem of_functionCheck (checked : input.functionCheck = true) :
    ∃ info,
      Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name =
          .ok info ∧
        ¬(info.hasInitAttribute || info.declarationMode = .simpleGround) ∧
        ConstructorCorrespondence.emitDefinitionUnpack input.directContext
            (input.declaration.params.size > input.directContext.closureMaxArgs &&
              info.boxedName)
            input.declaration =
          .ok [] := by
  unfold functionCheck at checked
  split at checked
  · next info found =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at checked
      refine ⟨info, found, ?_, ?_⟩
      · intro active
        rw [checked.1] at active
        cases active
      have unpacked := checked.2
      unfold unpackCheck at unpacked
      split at unpacked
      · next emitted => exact emitted
      · cases unpacked
  · cases checked

/-- When `bodyCheck` accepts the input at `parameterState`, the code emits a body and that body lowers
to Clight statements from `parameterState`. -/
theorem of_bodyCheck {parameterState : ToClight.State}
    (checked : input.bodyCheck parameterState = true) :
    ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
      ∃ statements finalState,
        (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
          .ok (statements, finalState) := by
  unfold bodyCheck at checked
  split at checked
  · next body emitted =>
      split at checked
      · next result lowered => exact ⟨body, emitted, result.1, result.2, lowered⟩
      · cases checked
  · cases checked

/-- When `entryCheck` accepts the input, the definition's parameters lower from the string table, every
emitted parameter is ready for its source parameter, the source identifiers agree, and the body
emits and lowers (`of_bodyCheck`). -/
theorem of_entryCheck (checked : input.entryCheck = true) :
    ∃ parameters parameterState,
      (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
          { stringTable := input.stringTable } =
        .ok (parameters, parameterState) ∧
      List.Forall₂ (ParameterReady input.directContext parameterState.locals)
        input.parameters input.function.parameters ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState) := by
  unfold entryCheck at checked
  split at checked
  · next parameters parameterState lowered =>
      simp only [Bool.and_eq_true] at checked
      exact ⟨parameters, parameterState, lowered, of_parametersReady checked.1.1,
        sourceIdentifiersAgree_of_check checked.1.2, input.of_bodyCheck checked.2⟩
  · cases checked

/-- `check` is sound. -/
theorem of_check {fragment : Fragment} (checked : input.check fragment = true) :
    input.Ready fragment := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨isCode, accepts⟩, lexical⟩, function⟩, entry⟩, names⟩, localNames⟩ := checked
  exact {
    value := input.value_of_isCode isCode
    accepts
    lexical := lexicalCheck_of_lexicalCheckBody lexical
    function := input.of_functionCheck function
    entry := input.of_entryCheck entry
    namesNodup := nodup_of_natNodupCheck_map _ names
    localNamesNodup := nodup_of_natNodupCheck_map _ localNames }

/--
The input with the evaluation `evaluation`, equal to `input.evaluation`, and the other fields
of `input`.
-/
def withEvaluation (evaluation : Evaluation) (evaluation_eq : input.evaluation = evaluation) :
    Input where
  recording := input.recording
  evaluation := evaluation
  inlineClosure := input.inlineClosure
  valid := evaluation_eq ▸ input.valid
  checks := evaluation_eq ▸ input.checks
  filtered := input.filtered
  kept := evaluation_eq ▸ input.kept
  clight1 := input.clight1
  definable := evaluation_eq ▸ input.definable
  index := input.index
  index_lt := evaluation_eq ▸ input.index_lt
  whole := input.whole
  contains := evaluation_eq ▸ input.contains
  starts := input.starts

/-- The input with an evaluation equal to its own is `input`. -/
theorem withEvaluation_eq (evaluation : Evaluation)
    (evaluation_eq : input.evaluation = evaluation) :
    input.withEvaluation evaluation evaluation_eq = input := by
  cases input
  subst evaluation_eq
  rfl

/--
`of_check` with the test run on the input with an evaluation equal to its own
(`withEvaluation`). The certifier passes the evaluation with each source identifier given by its
digits, which the kernel evaluates without decoding strings.
-/
theorem of_check_of_evaluation_eq {fragment : Fragment} {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).check fragment = true) :
    input.Ready fragment := by
  have ready := of_check _ checked
  rwa [withEvaluation_eq] at ready

end Input

/-! ## The body theorem of a fragment -/

/--
The header of `Config.lp64WithFacts inlineClosure` supplies the source-stage `lean_box` and
literal boundaries: from `Clight1.RuntimeHeader.build` for `false`, and from
`InlineRuntimeHeaderClight.build` for `true`.
-/
theorem headerCertificates : ∀ inlineClosure : Bool,
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
          (Config.lp64WithFacts inlineClosure).header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          (Config.lp64WithFacts inlineClosure).header)
  | false =>
      ⟨Clight1.BoxHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq,
        Clight1.LiteralRuntimeHeader.certificate_of_build _ _ _ Config.lp64Facts.header_eq⟩
  | true =>
      ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
          Config.lp64InlineClosureFacts.header_eq,
        GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
          Config.lp64InlineClosureFacts.header_eq⟩

/--
The header `input.header` supplies the source-stage `lean_box` and literal boundaries: those of
the header of `Config.lp64WithFacts input.inlineClosure` (`headerCertificates`), moved to its
filtered header (`withoutDefined`), which keeps `lean_alloc_ctor`, `lean_ctor_set` and the three
literal externs since the lowered definitions define no header declaration outside
`definableHeaderNames` (`input.definable`, `HeaderBoundary.keeps_of_definesOnly`).
-/
theorem Input.headerCertificates (input : Input) :
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context input.header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          input.header) := by
  have keep := fun (name : String) (fresh : name ∉ definableHeaderNames) =>
    Program.HeaderBoundary.keeps_of_definesOnly LP64ClightContext.sourceIdentifiersInjective
      input.definable fresh
  obtain ⟨⟨box⟩, ⟨literal⟩⟩ := Closing.headerCertificates input.inlineClosure
  rw [← input.header_eq]
  exact ⟨⟨box.withoutDefined (keep _ (by decide)) (keep _ (by decide))⟩,
    ⟨literal.withoutDefined (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide))⟩⟩

/--
The exact body certificate of a located root whose body is in the fragment
`fragment`, for a primitive set that meets the contract of the fragment:
`returnBodyCertificate` for a bare return, and `body_of_casesLine`
for a straight-line body or a body with `cases` blocks on bytes, from the `lean_box` and literal
boundaries `headers` of the header `header` of the program certificate `certified` (for the
header of `Config.lp64WithFacts inlineClosure`, `headerCertificates inlineClosure`).
-/
theorem bodyCertificate
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {main : Clight.Ident} {header : Program.HeaderBoundary}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context header main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {outerMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State} {code : Code .impure}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation}
    {fragment : Fragment}
    (root :
      LocatedRoot program runtime projectionIds directContext lowered
        continuation entryLocals entryTemps allocation outerMemory JoinEnv.empty sourceState code
        emitted)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (accepts : fragment.accepts directContext code = true)
    (contract : fragment.Contract primitives)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty sourceState code sourceResult)
    (headers :
      Nonempty (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context header) ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context header)) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals allocation)
        directContext LP64ClightContext.context (Clight1FunctionEntry program runtime) lowered
        continuation entryLocals entryTemps outerMemory JoinEnv.empty sourceState code
        sourceResult emitted) := by
  cases fragment with
  | straightLine | casesLine =>
      obtain ⟨⟨box⟩, ⟨literal⟩⟩ := headers
      exact root.body_of_casesLine (certified := certified)
        (functionDeclaration := functionDeclaration) checkedProgramInput directContext_eq
        functionNames box literal contract (Fragment.casesLine_of_accepts accepts)
        sourceTyped (BlockAllocation.Extends.refl _) sourceExecution
  | «return» =>
      cases code with
      | «return» fvarId =>
          obtain ⟨value, read, rfl⟩ := (Exec.return_iff _ _ _ _ _).mp sourceExecution
          exact root.returnBodyCertificate sourceTyped (BlockAllocation.Extends.refl _) read
      | _ => simp [Fragment.accepts] at accepts

namespace Input

variable (input : Input)

/-! ## The closing theorem -/

/--
**The Clight function of a ready declaration refines its impure LCNF body.**

For an input whose check for `fragment` holds (`Ready`), the Clight function
`input.function` of the assembled program `input.program` refines the body
`input.code` with parameters `input.parameters` under the contract of
`fragment` (`Refines`): for every runtime interface, every primitive set that
meets the contract, every choice of projection-helper identifiers, every list
of scalar arguments of the parameters' types, every memory and continuation,
and every source execution of the body from the entry state binding the
parameters to the arguments, the call of the function on the Clight values of
the arguments in `clightModel input.program runtime` takes Clight steps to a
state related to the same source result by `ResultRelation`
with the return continuation `continuation.callContinuation`.
-/
theorem refines {fragment : Fragment} (ready : input.Ready fragment) :
    Refines input.program input.function input.parameters input.code fragment.Contract := by
  intro runtime primitives contract projectionIds arguments typed initialMemory continuation
    sourceResult sourceExecution
  obtain ⟨info, functionInfo, active, unpacked⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, parametersReady, identifiersAgree,
    body, bodyEmission, statements, finalState, bodyLowering⟩ := ready.entry
  have casesLine := Fragment.casesLine_of_accepts ready.accepts
  obtain ⟨unpack, codeStatement, unpack_eq, code_eq, definitionBody⟩ :=
    emitFunctionDefinition_body functionInfo active ready.value input.definition_eq
  have unpack_nil : unpack = [] := Except.ok.inj (unpacked.symm.trans unpack_eq) |>.symm
  have codeStatement_eq : codeStatement = body :=
    Except.ok.inj (code_eq.symm.trans bodyEmission)
  have length_eq : input.function.parameters.length = (arguments.map scalarValue).length := by
    rw [List.length_map, ← forall₂_length parametersReady, ← List.length_map (f := (·.type)),
      ← typed, List.length_map]
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty input.program runtime input.function
      (arguments.map scalarValue) initialMemory ready.namesNodup
      (byValueType_of_parametersReady parametersReady) length_eq
  have injective : entryLocals.BlocksInjective :=
    Laws.functionEntryLocalBlocksInjective input.program runtime entry
  have stored :
      List.Forall₂
        (fun target value =>
          ∃ block, entryLocals target.1 = some (block, target.2) ∧
            Memory.dereference target.2 entryMemory block Offset.zero .full value)
        input.function.parameters (arguments.map scalarValue) := by
    cases entry with
    | intro allocatedMemory namesNodup allocation binding temporaries =>
        rw [List.map_append] at namesNodup
        exact BindParameters.readback injective binding (List.nodup_append.mp namesNodup).1
          (canonical_of_parametersReady parametersReady typed)
  have entries := argumentEntries parametersReady typed stored
  obtain ⟨origins⟩ := entryOrigins (loweringState := parameterState) parametersReady
  let placement :
      EmittedFunctionStartPlacement input.directContext input.code LP64ClightContext.context
        input.lowered continuation := {
    definition := input.definition
    stringTable := input.stringTable
    parameters := parameters
    parameterState := parameterState
    bodyInitialLoweringState := parameterState
    bodyFinalLoweringState := finalState
    surfaceOuterBefore := []
    body := body
    entryName := "_start"
    entryLabel := LP64ClightContext.sourceIdentifier "_start"
    clightOuterBefore := []
    bodyStatements := statements
    bodyEmission := bodyEmission
    definitionBody := by rw [definitionBody, unpack_nil, codeStatement_eq]
    parametersLowering := parametersLowering
    entryIdentifier := rfl
    outerBeforeLowering := by
      rw [ToClight.lowerStatements]
      rfl
    bodyLowering := bodyLowering
    functionLowering := input.lowered_eq
    outerLabelsAbsent := by
      intro statement member
      simp at member }
  have rootInvariant :
      AllocationRootRuntimeInvariant input.program runtime projectionIds
        input.directContext input.function parameterState entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (entryState input.parameters arguments) input.code :=
    AllocationRootRuntimeInvariant.ofFunctionEntry input.parameters
      (GeneratedFunctionStateRelation.ofEmptyHeap (entryState_heap _ _)
        (entryState_next _ _) (Memory.functionEntry_localAllocationInvariant _ _ entry))
      (bodyGlobals input.code) (Readiness.ContextCoversGlobals.ofConstructorTags _ _)
      (codeReady_of_lexicalCheck_parameters casesLine ready.lexical)
      origins (entryReads entries)
      { loweringIdentifiers := identifiersAgree
        localNamesInjective := localNamesInjective_of_nodup
          (EmitC.Resolve.FunctionSection.context_localName input.resolved input.runtime) ready.localNamesNodup
        localBlocksInjective := injective
        functionAllocation :=
          ⟨allocator input.program runtime, arguments.map scalarValue, initialMemory,
            entryTemps, entryMemory, entry⟩ }
  have rootEnvironment :
      RootEnvironment input.program runtime projectionIds input.directContext
        input.lowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty
        (entryState input.parameters arguments) input.code placement
        (fun memory => memory = entryMemory) := {
    entryInvariant := fun _ atEntry => by
      subst atEntry
      exact rootInvariant }
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  obtain ⟨root⟩ :=
    rootEnvironment.toLocatedSection
        (outerMemory := entryMemory) rfl functionSection member
        rfl functionInfo active ready.value input.definition_eq
        (CasesLineReady.selfCallsReady casesLine)
        (CasesLineReady.partialApplicationsReady casesLine)
        (PartialApplicationLocalReadiness.Environment.empty
        (CasesLineReady.localPartialApplicationsReady casesLine))
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program runtime)
        (clightContext := LP64ClightContext.context) input.directContext input.function := {
    code := input.code
    lowered := input.lowered
    continuation := continuation
    placement := placement
    function_eq := rfl
    baseContext := input.resolved.context input.runtime
    declaration := input.declaration
    info := info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := functionInfo
    active := active
    value_eq := ready.value
    emission := input.definition_eq }
  obtain ⟨certificate⟩ :=
    bodyCertificate (certified := input.programCertificate) (functionDeclaration := input.declaration)
      root rfl rfl functionNames ready.accepts contract (entryState_typed entries)
      sourceExecution input.headerCertificates
  obtain ⟨traces, steps⟩ := certificate.internalExecution rfl entry
  exact ⟨entryLocals, _, traces, _, steps, certificate.resultRelated⟩

/--
**The Clight function of a ready declaration returns the value its body computes.**

When the body returns the scalar `result` under `literalPrimitives` on the
typed scalar arguments `arguments`, as computed by `run`, the call of
`input.function` on the Clight values of `arguments` returns the Clight value
of `result` (`Returns`), from every memory and continuation of every runtime
interface.
-/
theorem returns {fragment : Fragment} (ready : input.Ready fragment)
    {arguments : List CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type))
    {result : CertiLean.Runtime.Scalar} {finalState : CertiLean.Runtime.State}
    (ran :
      run (entryState input.parameters arguments) input.code =
        some (.scalar result, finalState)) :
    Returns input.program input.function arguments result :=
  (input.refines ready).returns (fragment.contract_literalPrimitives) typed (run_sound ran)

end Input

end Closing

end CertiLean.EndToEnd
