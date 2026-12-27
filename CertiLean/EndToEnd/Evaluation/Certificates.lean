/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.Program.Certificate
public import CertiLean.Quote.LCNF
public import CertiLean.Quote.Surface

/-!
# Generic certificate constructors

Three constructors build the certificates of a generated C file from the
emitter's equations and finite checks:

* `Pipeline.GeneratedCTranslationUnitCertificate.ofChecks`, the
  translation-unit certificate of a file equal to `fileHeaderText moduleName
  imports ++ unit.render ++ initialization ++ fileFooterText`, with its
  function-section and file-envelope certificates;
* `Clight.Certificate.ofChecks`, the complete-Clight certificate from a
  translation-unit certificate and the typed initialization sections;
* `Program.Certificate.ofChecks`, the complete-program certificate from
  a complete-Clight certificate and the CompCert program assembly.

The end-to-end certificates obtain each check by `decide +kernel` and pass it
here instead of assembling the certificate structures by hand.

The module also holds the `ToExpr` instances for the values that `kernel_eval`
writes back as literals when it evaluates the transparent pipeline
(`EndToEnd.evaluate`): the CompCert 3.18 Clight syntax, the Surface-C syntax
the emitter produces, the typed initialization and entry-point sections, the
lowering results, the runtime-header boundary, and the emitter's function
table. None of them is trusted: `kernel_eval` proves that the evaluated term
is definitionally equal to the literal, so a wrong quotation fails in the
kernel. Impure LCNF signatures are quoted by `Quote.quoteSignature`; a
signature that cannot be quoted (one with metavariables or metadata in its
types) becomes an unknown constant, which the kernel rejects.
-/

@[expose] public section

namespace CertiLean.Tactic.Quote

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-! ## CompCert 3.18 Clight -/

deriving instance ToExpr for Clight.Positive
deriving instance ToExpr for Clight.IntSize
deriving instance ToExpr for Clight.FloatSize
deriving instance ToExpr for Clight.Attr
deriving instance ToExpr for Clight.CallingConvention
deriving instance ToExpr for Clight.CType
deriving instance ToExpr for Clight.UnaryOperation
deriving instance ToExpr for Clight.BinaryOperation
deriving instance ToExpr for Clight.Expr
deriving instance ToExpr for Clight.LowType
deriving instance ToExpr for Clight.ExternalType
deriving instance ToExpr for Clight.Signature
deriving instance ToExpr for Clight.MemoryChunk
deriving instance ToExpr for Clight.ExternalFunction
deriving instance ToExpr for Clight.Statement
deriving instance ToExpr for Clight.Function
deriving instance ToExpr for Clight.Fundef
deriving instance ToExpr for Clight.InitData
deriving instance ToExpr for Clight.GlobVar
deriving instance ToExpr for Clight.GlobDef
deriving instance ToExpr for Clight.StructOrUnion
deriving instance ToExpr for Clight.Member
deriving instance ToExpr for Clight.CompositeDefinition

/-! ## Surface C and the typed initialization sections -/

deriving instance ToExpr for InitializationClight.Statement
deriving instance ToExpr for InitializationClight.Section
deriving instance ToExpr for InitializationClight.Program
deriving instance ToExpr for EntryPointClight.MainArity
deriving instance ToExpr for EntryPointClight.Program
deriving instance ToExpr for Clight.GeneratedSections

/-! ## Lowering results and the header boundary -/

deriving instance ToExpr for ToClight.StringTable
deriving instance ToExpr for ToClight.LoweredFunction
deriving instance ToExpr for ToClight.LoweredTranslationUnit
deriving instance ToExpr for Program.HeaderBoundary

/-! ## The emitter's function table -/

/--
An impure signature as the term `Quote.quoteSignature` builds, or the unknown
constant `CertiLean.Tactic.Quote.unquotable` if it has no quotation.
-/
instance : ToExpr (Signature .impure) where
  toExpr signature :=
    match quoteSignature signature with
    | .ok quoted => quoted
    | .error _ => mkConst `CertiLean.Tactic.Quote.unquotable
  toTypeExpr := mkApp (mkConst ``Signature) impure

deriving instance ToExpr for Direct.ReferenceMode
deriving instance ToExpr for Direct.CallMode
deriving instance ToExpr for SimpleGroundArg
deriving instance ToExpr for SimpleGroundExpr
deriving instance ToExpr for Direct.FunctionInfo
deriving instance ToExpr for Resolve.FunctionTable

end CertiLean.Tactic.Quote


namespace CertiLean.EmitC.Pipeline

open CertiLean.CompCert.V318
open CertiLean.EndToEnd

/--
The translation-unit certificate of a file `output` equal to
`fileHeaderText moduleName resolved.environment.imports ++ unit.render ++
initialization ++ fileFooterText`, built from the emitter's equations for `unit`
and `initialization`, the section readiness check, the callable-occurrence
check of `unit`, and the success of its Clight lowering.
-/
def GeneratedCTranslationUnitCertificate.ofChecks
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context} {unit : Surface.TranslationUnit}
    {initialization : String}
    (target_eq : runtime.target = clightContext.target)
    (ready : (FunctionSectionReadiness.check resolved runtime).isSome = true)
    (emit_eq : resolved.emit runtime = .ok unit)
    (callable :
      (PartialApplicationCallableReadiness.check resolved runtime unit).isOk = true)
    (lowers : (ToClight.lowerTranslationUnit clightContext unit).isOk = true)
    (initialization_eq :
      Initialization.initializationAndMainText moduleName resolved.environment
          resolved.localDeclarations =
        .ok initialization)
    (output_eq :
      output =
        Envelope.fileHeaderText moduleName resolved.environment.imports ++
          unit.render ++ initialization ++ Envelope.fileFooterText) :
    GeneratedCTranslationUnitCertificate moduleName declarationNames output
      resolved runtime clightContext where
  envelope := {
    functionSection := {
      target_eq
      readiness := (FunctionSectionReadiness.check resolved runtime).get ready
      unit
      emit_eq
      partialApplications := okValue _ callable
      before := Envelope.fileHeaderText moduleName resolved.environment.imports
      after := initialization ++ Envelope.fileFooterText
      output_eq := by rw [output_eq]; simp only [String.append_assoc]
      lowered := okValue _ lowers
      lower_eq := eq_okValue _ _ }
    initializationAndMain := initialization
    header_eq := rfl
    footer_eq := rfl }
  initializationText := initialization
  initialization_render_eq := initialization_eq
  envelope_initialization_eq := rfl

end CertiLean.EmitC.Pipeline

namespace CertiLean.EmitC.Clight

open CertiLean.EndToEnd

/--
The complete-Clight certificate of `output` from its translation-unit
certificate `source`, the typed sections and their rendering, the
callable-occurrence check of the complete unit, and the success of its Clight
lowering.
-/
def Certificate.ofChecks
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    (source :
      Pipeline.GeneratedCTranslationUnitCertificate moduleName declarationNames
        output resolved runtime context)
    {sections : GeneratedSections}
    (build_eq :
      build moduleName resolved.environment resolved.localDeclarations =
        .ok sections)
    (render_eq : sections.render = source.initializationText)
    (callable :
      (PartialApplicationCallableReadiness.check resolved runtime
        (sections.withFunctionSection source.envelope.functionSection.unit
          context.target.charSignedness)).isOk = true)
    (lowers :
      (ToClight.lowerTranslationUnit context
        (sections.withFunctionSection source.envelope.functionSection.unit
          context.target.charSignedness)).isOk = true) :
    Certificate moduleName declarationNames output resolved runtime context where
  source
  sections
  build_eq
  render_eq
  partialApplications := okValue _ callable
  lowered := okValue _ lowers
  lower_eq := eq_okValue _ _

end CertiLean.EmitC.Clight

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.EndToEnd

/--
The complete-program certificate of `output` from its complete-Clight
certificate, with the string globals in the order of the lowering, and the
success of the CompCert program assembly.
-/
def Certificate.ofChecks
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Clight.Certificate moduleName declarationNames output resolved
        runtime context)
    (assembles :
      (Program.assemble context header certified.lowered
        ⟨certified.lowered.stringGlobals, List.Perm.refl _⟩ main).isOk = true) :
    Certificate moduleName declarationNames output resolved runtime context
      header main :=
  .ofUnit certified ⟨certified.lowered.stringGlobals, List.Perm.refl _⟩ (okValue _ assembles)
    (eq_okValue _ _)

/-- The certified program has each definition found by lookup in the lowered unit that is neither a
declaration nor an initializer of the module (`final`). -/
theorem Certificate.lookup_lowered
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate : Certificate moduleName declarationNames output resolved runtime context header main)
    {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (found : certificate.clight.lowered.definitions.lookup identifier = some definition)
    (final : definition.isFinal certificate.own = true) :
    certificate.program.definitions.lookup identifier = some definition := by
  have member := certificate.loweredDefinition_mem (mem_of_lookup found) final
  obtain ⟨before, after, splitDefs⟩ := List.append_of_mem member
  have distinct := certificate.definitionNamesNodup
  rw [splitDefs, List.map_append, List.map_cons] at distinct
  have apart := (List.nodup_append.mp distinct).2.2
  refine List.lookup_eq_some_iff.mpr ⟨before, after, splitDefs, ?_⟩
  intro row belongs
  exact bne_iff_ne.mpr (apart row.1 (List.mem_map_of_mem belongs) identifier List.mem_cons_self).symm

end CertiLean.EmitC.Program
