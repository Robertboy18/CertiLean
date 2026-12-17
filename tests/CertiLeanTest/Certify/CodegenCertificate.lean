/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.EmptyByte
import CertiLean.EndToEnd.FlipLoop.Execution
import CertiLeanTest.EndToEnd.JoinLit.Execution
import CertiLean.EndToEnd.KeepOpt

/-!
# Tests of `certilean_certificate`

`EndToEnd.EmptyByte` states its certificate lemmas with `certilean_certificate`
(`Tactic/Certify/Certificate.lean`): the `#check`s below pin their names and statements. The
kinds `valid`, `lowered_eq` (with a function), `definitions_length`, `parametersChecked`,
`identifiersChecked` and `emitJoinPoints_eq` (in `EndToEnd.FlipLoop`), `value_eq`, `lowered_eq`,
`lookup_identifier`, `function_mem`, `namesNodup`, `declaration_mem`, `localType`,
`startState_identifiers` and `compatibility` (in `EndToEnd.JoinLit`) and `emitJoinPoints_eq` (in
`EndToEnd.KeepOpt`) are pinned the same way. The last tests show that the command rejects an
unknown kind, an argument the kind does not take and a missing argument the kind needs.
-/

namespace CertiLean.EndToEnd.EmptyByte

/--
info: CertiLean.EndToEnd.EmptyByte.render_eq : evaluation.sections.render = recording.initializationText
-/
#guard_msgs in
#check render_eq

/-- info: CertiLean.EndToEnd.EmptyByte.checks : Evaluation.Checks Config.lp64Facts recording evaluation -/
#guard_msgs in
#check checks

/-- info: CertiLean.EndToEnd.EmptyByte.checked_input : checked.input = programCertificate.program -/
#guard_msgs in
#check checked_input

/--
info: CertiLean.EndToEnd.EmptyByte.definition_eq :
  EmitC.Direct.emitFunctionDefinition (resolved.context runtime) internalDeclaration = Except.ok (some definition)
-/
#guard_msgs in
#check definition_eq

/--
info: CertiLean.EndToEnd.EmptyByte.requireFunction_eq :
  EmitC.Direct.requireFunction (resolved.context runtime) internalDeclaration.name = Except.ok information
-/
#guard_msgs in
#check requireFunction_eq

/--
info: CertiLean.EndToEnd.EmptyByte.startState_locals : startState.locals = [parameterBinding]
-/
#guard_msgs in
#check startState_locals

/--
info: CertiLean.EndToEnd.EmptyByte.parameterLookup :
  EmitC.ToClight.findLocal? parameterName startState.locals = some parameterBinding
-/
#guard_msgs in
#check parameterLookup

/--
info: CertiLean.EndToEnd.EmptyByte.parameterTypeTranslation :
  EmitC.ToClight.ofType EmitC.LP64ClightContext.context EmitC.Surface.CType.uint8 = Except.ok parameterBinding.type
-/
#guard_msgs in
#check parameterTypeTranslation

/-- info: CertiLean.EndToEnd.EmptyByte.lowered_variables : lowered.function.variables = [] -/
#guard_msgs in
#check lowered_variables

end CertiLean.EndToEnd.EmptyByte

namespace CertiLean.EndToEnd.FlipLoop

/-- info: CertiLean.EndToEnd.FlipLoop.valid : Evaluation.Valid Config.lp64 recording evaluation -/
#guard_msgs in
#check valid

/--
info: CertiLean.EndToEnd.FlipLoop.lowered_eq :
  EmitC.ToClight.lowerFunction clightContext function.definition function.stringTable = Except.ok lowered
-/
#guard_msgs in
#check lowered_eq

/-- info: CertiLean.EndToEnd.FlipLoop.definitions_length : evaluation.definitions.length = 1 -/
#guard_msgs in
#check definitions_length

/--
info: CertiLean.EndToEnd.FlipLoop.parametersChecked :
  parametersReady directContext startState.locals declaration.params.toList lowered.function.parameters = true
-/
#guard_msgs in
#check parametersChecked

/-- info: CertiLean.EndToEnd.FlipLoop.identifiersChecked : identifiersAgree startState = true -/
#guard_msgs in
#check identifiersChecked

/--
info: CertiLean.EndToEnd.FlipLoop.joinPoints :
  EmitC.Direct.emitJoinPoints directContext (LoopParameters.loopCode trueArm) = Except.ok []
-/
#guard_msgs in
#check joinPoints

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.JoinLit

/--
info: CertiLean.EndToEnd.JoinLit.value_eq : internalDeclaration.value = Lean.Compiler.LCNF.DeclValue.code code
-/
#guard_msgs in
#check value_eq

/--
info: CertiLean.EndToEnd.JoinLit.lowered_eq : EmitC.ToClight.lowerFunction clightContext definition = Except.ok lowered
-/
#guard_msgs in
#check lowered_eq

/--
info: CertiLean.EndToEnd.JoinLit.lookup_identifier :
  List.lookup identifier checked.input.definitions =
    some (CompCert.V318.Clight.GlobDef.function (CompCert.V318.Clight.Fundef.internal lowered.function))
-/
#guard_msgs in
#check lookup_identifier

/--
info: CertiLean.EndToEnd.JoinLit.function_mem :
  (identifier, CompCert.V318.Clight.GlobDef.function (CompCert.V318.Clight.Fundef.internal lowered.function)) ∈
    checked.input.definitions
-/
#guard_msgs in
#check function_mem

/--
info: CertiLean.EndToEnd.JoinLit.namesNodup :
  (List.map Prod.fst (lowered.function.parameters ++ lowered.function.variables)).Nodup
-/
#guard_msgs in
#check namesNodup

/--
info: CertiLean.EndToEnd.JoinLit.declaration_mem : internalDeclaration ∈ resolved.internalized.declarations.toList
-/
#guard_msgs in
#check declaration_mem

/--
info: CertiLean.EndToEnd.JoinLit.b_localType :
  directContext.localType (uniqFVarId 1) = some Lean.Compiler.LCNF.ImpureType.uint8
-/
#guard_msgs in
#check b_localType

/--
info: CertiLean.EndToEnd.JoinLit.startState_identifiers :
  EmitC.ToClight.State.SourceIdentifiersAgree EmitC.LP64ClightContext.context startState
-/
#guard_msgs in
#check startState_identifiers

/--
info: CertiLean.EndToEnd.JoinLit.compatibility :
  EmitC.RuntimeRefinement.NatLiteralTargetCompatibility directContext EmitC.LP64ClightContext.context
-/
#guard_msgs in
#check compatibility

end CertiLean.EndToEnd.JoinLit

namespace CertiLean.EndToEnd.KeepOpt

/--
info: CertiLean.EndToEnd.KeepOpt.emitJoinPoints_eq : EmitC.Direct.emitJoinPoints directContext code = Except.ok []
-/
#guard_msgs in
#check emitJoinPoints_eq

end CertiLean.EndToEnd.KeepOpt

namespace CertiLean.EndToEnd.EmptyByte

/--
error: certilean_certificate: unknown kind emitted_eq; the kinds are [emit_eq,
 initializationText_eq,
 build_eq,
 render_eq,
 checks,
 checked_input,
 definition_eq,
 requireFunction_eq,
 valid,
 lowered_eq,
 lookup_identifier,
 function_mem,
 value_eq,
 namesNodup,
 definitions_length,
 declaration_mem,
 emitJoinPoints_eq,
 localType,
 parametersChecked,
 identifiersChecked,
 startState_identifiers,
 compatibility,
 startState_locals,
 parameterLookup,
 parameterTypeTranslation,
 lowered_variables,
 lowered_parameters,
 params_eq,
 directContext_target,
 selfCallsReady,
 globalsCovered,
 prelude_nodup,
 lowered_disjoint,
 resolved,
 runtime,
 declarationNames,
 functionSection,
 initializationText,
 output,
 translationUnit,
 functionSectionCertificate,
 unit,
 clight,
 strings,
 programCertificate,
 assembled,
 checked,
 function,
 definition,
 lowered,
 identifier,
 directContext,
 information,
 declaration,
 parameterBinding,
 parameterLowering,
 startState,
 body,
 bodyLowering,
 placement,
 functionNames,
 programEnvironment,
 closedPrimitives,
 entryState,
 callee]
-/
#guard_msgs in
certilean_certificate emitted_eq

/-- error: certilean_certificate: checks takes no argument declaration; it takes [name, facts] -/
#guard_msgs in
certilean_certificate checks (declaration := internalDeclaration)

/-- error: certilean_certificate: localType needs (type := t) -/
#guard_msgs in
certilean_certificate localType (fvar := Lean.Compiler.LCNF.FVarId.mk `x)

/-- error: certilean_certificate: definitions_length needs (length := n) -/
#guard_msgs in
certilean_certificate definitions_length

end CertiLean.EndToEnd.EmptyByte
