/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.LinkImport
import CertiLean.EndToEnd.Closing.ImportCall

/-!
# The caller's import call of `tagByte` follows the callee's certificate

The caller's C file of LinkCaller declares the C function of `tagByte` as an `EF_external`
function named `tagName` (`tagExternal_eq`). Its runtime here is the generated runtime
of the caller's program over the import interface of the callee's program,
`GeneratedRuntime (ImportRuntimeLayer.interface tagByte.certified.program tagImports) callerProgram
dispatcherIds`: the data and closure layers of the caller over the import call of `tagByte`,
which runs its C function in the callee's program at its dispatcher.

* `tagImports_excludesOn`: the import interface has no transition for a payload of the generated
  runtime (`ImportRuntimeLayer.excludesOn_interface`), so it is a `base` of the scope "every
  `base` with `GeneratedRuntime.ExcludesOn base`".
* `calleeCallsRefine`: the certificate of `tagByte` is the contract of the calls of `tagByte`
  that its own declaration types (`Closing.Input.CalleeEntryReady.callsRefine_importModule` at
  `resultTypesAgree_self`), so a result is typed by the callee's declaration.
* `tagByte_importCallsRefine` (compiler IR → C refinement, every premise closed): the calls of `tagByte` of the
  primitives of its caller (`Source.Model.prims.importModule [tagByte.certified.declaration]`) that
  the callee's declaration types refine as external calls of the caller's declaration of
  `tagByte` in that runtime (`ImportCallsRefine`), from `calleeCallsRefine`, through
  `importCallsRefine_of_callsRefine`. No premise is assumed.
* `tagByte_fundefCallRunAt`: each such typed call gives the call run of the caller's external
  definition of `tagByte` (`FundefCallRunAt`), with which
  `GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids` runs the caller's
  statement of a `let` of `tagByte` to the caller's frame.
* `tagTarget_check`: the `let` of `tagByte` in the body of `callTag` (`tagLet`, `callTag_value`)
  passes the check of the import target `tagTarget` (`ImportTarget.check`), the `EF_external`
  declaration of `tagExternals` in the caller's program, at the typing by the callee's
  declaration; `tagTarget_check_caller` (rejection): the check fails at the caller's own
  declarations, which do not name `tagByte`.
* `tagImportCall`: from the check, the `ImportCallLet` of that `let` (`ImportTarget.elim_check`)
  with the call runs of its definition (`ImportCallsRefine.fundefCalls`): the premises `calls`
  and `call` of `LocatedRecursiveWith.importCallLet` and `importCallLet_of_check`; their runtime
  premises (the argument setups, the continuation) are not instantiated here.
* `not_importCall_unlisted` (rejection): the import interface answers no call of an external
  function to which the import map assigns no function
  (`ImportRuntimeLayer.not_externalCall_interface`). The relation itself does not ask for a
  certificate of a mapped callee: `importCallsRefine_of_callsRefine` builds the refinement from
  one, but nothing here rejects a mapped callee without one. `certilean callTag` still rejects the
  caller (LinkCaller): the body validator has no node for a call that resolves to an external
  function definition of the caller's program.
-/

namespace CertiLeanTest.Certify.LinkImportCall

open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Certify.LinkCallee CertiLeanTest.Certify.LinkCaller
open CertiLeanTest.Certify.LinkImport

/-- The external function and the parameter types of the caller's declaration of `tagByte`
(`tagDeclaration`), when it is an `EF_external` declaration. -/
noncomputable def tagExternal : Option (Clight.ExternalFunction × List Clight.CType) :=
  match tagDeclaration with
  | .function (.external external arguments _ _) => some (external, arguments)
  | _ => none

/-- The signature of the caller's declaration of `tagByte`: one byte argument, a pointer
result. -/
def tagSignature : Clight.Signature :=
  { arguments := [.int8Unsigned], result := .pointer }

/-- The caller's declaration of `tagByte` is the `EF_external` declaration of the external
function named `tagName` with the signature `tagSignature`, at the parameter types of the C
function of `tagByte`. -/
theorem tagExternal_eq :
    tagExternal =
      some (.external tagName tagSignature, tagByte.certified.function.parameters.map Prod.snd) := by
  kernel_rfl

/-- The external functions of the caller's calls into the callee: `tagByte` is called through the
external function of the caller's declaration of it (`tagExternal`). -/
noncomputable def tagExternals :
    Lean.Name → Option (Clight.ExternalFunction × List Clight.CType) :=
  fun name => if name = ``tagByte then tagExternal else none

/-- The import interface of the callee's program at `tagImports` has no transition for a payload
of the generated runtime: `tagImports` assigns a function only at `tagName`. -/
theorem tagImports_excludesOn :
    GeneratedRuntime.ExcludesOn
      (ImportRuntimeLayer.interface tagByte.certified.program tagImports) :=
  ImportRuntimeLayer.excludesOn_interface fun _ payload => by
    rcases payload with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> kernel_rfl

/-- The certificate of `tagByte` is the contract of the calls of `tagByte` that its own declaration
types, in the checked program of `tagByte`: a typed result has the type of the callee's
declaration (`resultTypesAgree_self`). -/
theorem calleeCallsRefine :
    CallsRefine tagByte.certified.program (dispatcher tagByte.certified.program) dispatcherIds
      [tagByte.certified.declaration] tagByte.certified.input.functions
      (Source.Model.prims.importModule [tagByte.certified.declaration]).call :=
  tagByte.certified.ready.toCalleeEntryReady.callsRefine_importModule tagByte.certified.refines rfl
    (resultTypesAgree_self _)

/-- **The caller's import calls of `tagByte` follow its certificate (compiler IR → C refinement, every premise
closed).** Every call of `tagByte` of the primitives of its caller that the callee's declaration
types keeps the caller's local reads, and the external call of the caller's declaration of
`tagByte` (`tagExternals`) in the generated runtime of the caller's program over the import
interface refines it (`ImportCallsRefine`), from the certificate of `tagByte`
(`calleeCallsRefine`) through `importCallsRefine_of_callsRefine`. -/
theorem tagByte_importCallsRefine :
    ImportCallsRefine callerProgram
      (GeneratedRuntime (ImportRuntimeLayer.interface tagByte.certified.program tagImports)
        callerProgram dispatcherIds)
      dispatcherIds [tagByte.certified.declaration] tagExternals
      (Source.Model.prims.importModule [tagByte.certified.declaration]).call :=
  importCallsRefine_of_callsRefine calleeCallsRefine fun name external parameterTypes mapped => by
    unfold tagExternals at mapped
    split at mapped
    · next named =>
        subst named
        rw [tagExternal_eq] at mapped
        cases mapped
        refine ⟨tagByte.certified.function, ?_, by kernel_rfl, rfl⟩
        show (if _ then _ else _) = _
        rw [ite_eq_left (by kernel_rfl)]
        rfl
    · cases mapped

/-- **The call run of the caller's `let` of `tagByte`.** Every typed call of `tagByte` of the
primitives of its caller has a `FundefCallRunAt` of the caller's external definition of `tagByte`
in that runtime, at every result type and calling convention of the definition, from
`tagByte_importCallsRefine` (`ExternalCallRunAt.fundefCallRunAt`): the call run with which
`GeneratedFunctionStateRelation.fundefCallAssignment_after_of_avoids` runs the caller's statement
of a `let` of `tagByte` to the caller's frame. -/
theorem tagByte_fundefCallRunAt {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed :
      typedCalls [tagByte.certified.declaration]
        (Source.Model.prims.importModule [tagByte.certified.declaration]).call ``tagByte arguments
        state finalState result)
    (resultType : Clight.CType) (convention : Clight.CallingConvention) :
    FundefCallRunAt (fun _ _ _ => True) callerProgram
      (GeneratedRuntime (ImportRuntimeLayer.interface tagByte.certified.program tagImports)
        callerProgram dispatcherIds)
      dispatcherIds
      (.external (.external tagName tagSignature)
        (tagByte.certified.function.parameters.map Prod.snd) resultType convention)
      (tagByte.certified.function.parameters.map Prod.snd)
      (ModuleResultTyped [tagByte.certified.declaration] ``tagByte) arguments state
      finalState result :=
  (tagByte_importCallsRefine _ _ _ _ _ typed _ _
    (by simp [tagExternals, tagExternal_eq])).2.fundefCallRunAt resultType convention

/-- **A call of a callee without an import stays unanswered**: the import interface at
`tagImports` answers no call of the external function named like a C function of the callee's
module that `tagImports` does not list (`ImportRuntimeLayer.not_externalCall_interface`), at every
signature, so the route gives no contract for such a call. -/
theorem not_importCall_unlisted (signature : Clight.Signature) {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : Unit} {result : Value} :
    ¬ (ImportRuntimeLayer.interface tagByte.certified.program tagImports).externalCall
      (.external "lp_certiLean_CertiLeanTest_Certify_LinkCallee_untagged" signature)
      arguments memory trace result finalMemory :=
  ImportRuntimeLayer.not_externalCall_interface
    (by simp [tagImports, Clight.namedImports, List.lookup]; kernel_rfl)

noncomputable section

/-- The `let` of the body of `callTag`, `let _x.1 := tagByte x` (`callTag_value`). -/
def tagLet : LetDecl .impure :=
  match callTagInput.declaration.value with
  | .code (.let declaration _) => declaration
  | _ => default

/-- The body of `callTag` is the `let` `tagLet` followed by the return of its variable. -/
theorem callTag_value :
    callTagInput.declaration.value = .code (.let tagLet (.return tagLet.fvarId)) := by
  kernel_rfl

/-- The import target of `tagByte` in the caller's program: the `EF_external` declaration of the
external function of `tagExternals` at `tagIdentifier`, at the parameter types, return type and
calling convention of the C function of `tagByte`. -/
def tagTarget : ImportTarget callerProgram tagExternals where
  name := ``tagByte
  identifier := tagIdentifier
  external := .external tagName tagSignature
  parameterTypes := tagByte.certified.function.parameters.map Prod.snd
  resultType := tagByte.certified.function.returnType
  convention := tagByte.certified.function.callingConvention
  externalLookup := by simp [tagExternals, tagExternal_eq]
  member := by
    have declaration : tagDeclaration = .function (.external (.external tagName tagSignature)
        (tagByte.certified.function.parameters.map Prod.snd) tagByte.certified.function.returnType
        tagByte.certified.function.callingConvention) := by kernel_rfl
    exact declaration ▸ tagDeclaration_mem
  definitionNamesNodup :=
    (callerValid.programCertificate Config.lp64Facts callerChecks).definitionNamesNodup

/-- The caller's `let` of `tagByte` passes the check of `tagTarget` at the typing by the callee's
declaration. -/
theorem tagTarget_check :
    tagTarget.check callTagInput.directContext callTagInput.function [tagByte.certified.declaration]
      tagLet (.return tagLet.fvarId) = true := by
  decide +kernel

/-- **A typing context without a declaration of `tagByte` is rejected**: the check of the same
`let` fails at the caller's own declarations, which do not name `tagByte`
(`CallResultType.checkModule`), so the route asks for the callee's declarations. -/
theorem tagTarget_check_caller :
    tagTarget.check callTagInput.directContext callTagInput.function
      callerRecording.localDeclarations.toList tagLet (.return tagLet.fvarId) = false := by
  decide +kernel

/-- The calling convention of the caller's declaration of `lean_initialize`: unprototyped. -/
def initializeConvention : Clight.CallingConvention := { unprototyped := true }

/-- The external function of the caller's declaration of `lean_initialize`, the other `EF_external`
declaration of the caller's program: no arguments, no result. -/
def initializeExternal : Clight.ExternalFunction :=
  .external "lean_initialize"
    { arguments := [], result := .void, callingConvention := initializeConvention }

/-- The caller's program declares `lean_initialize` as `initializeExternal` under the identifier of
its C name. -/
theorem initialize_mem :
    (EmitC.LP64ClightContext.sourceIdentifier "lean_initialize",
      .function (.external initializeExternal [] .void initializeConvention)) ∈
      callerProgram.input.definitions :=
  callerValid.mem_program Config.lp64Facts callerChecks
    (mem_of_lookup (show callerEvaluation.lowered.definitions.lookup
      (EmitC.LP64ClightContext.sourceIdentifier "lean_initialize") = _ by kernel_rfl))

/-- A wrong entry of the external functions of the caller's calls: `tagByte` mapped to the external
function of the caller's declaration of `lean_initialize`. -/
def wrongExternals : Lean.Name → Option (Clight.ExternalFunction × List Clight.CType) :=
  fun name => if name = ``tagByte then some (initializeExternal, []) else none

/-- The import target of `tagByte` at the wrong entry `wrongExternals`: the caller's declaration of
`lean_initialize`. -/
def wrongTarget : ImportTarget callerProgram wrongExternals where
  name := ``tagByte
  identifier := EmitC.LP64ClightContext.sourceIdentifier "lean_initialize"
  external := initializeExternal
  parameterTypes := []
  resultType := .void
  convention := initializeConvention
  externalLookup := by simp [wrongExternals]
  member := initialize_mem
  definitionNamesNodup :=
    (callerValid.programCertificate Config.lp64Facts callerChecks).definitionNamesNodup

/-- **A wrong entry of the external functions is rejected**: the check of the caller's `let` of
`tagByte` fails at `wrongTarget`, a declaration of the caller's program that is not the one of
`tagByte`. The C name of `tagByte` has the identifier `tagIdentifier`, not the identifier of
`lean_initialize`, and the arguments of the `let` do not have the declaration's (empty) parameter
types, so the route gives no import call through it. -/
theorem wrongTarget_check :
    wrongTarget.check callTagInput.directContext callTagInput.function [tagByte.certified.declaration]
      tagLet (.return tagLet.fvarId) = false := by
  decide +kernel

/-- **The caller's `let` of `tagByte` is an import call that follows the callee's certificate**:
the `ImportCallLet` of `tagLet` from `tagTarget_check` (`ImportTarget.elim_check`), and every call
of `tagByte` of the primitives of its caller that the callee's declaration types has the call run
of its definition (`ImportCallsRefine.fundefCalls` at `tagByte_importCallsRefine`): the premises
`calls` and `call` of `LocatedRecursiveWith.importCallLet`. -/
theorem tagImportCall :
    ∃ call : ImportCallLet callerProgram callTagInput.directContext callTagInput.function
        tagExternals tagLet,
      call.name = ``tagByte ∧
        ∀ values state finalState result,
          typedCalls [tagByte.certified.declaration]
              (Source.Model.prims.importModule [tagByte.certified.declaration]).call call.name
              values state finalState result →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              FundefCallRunAt (fun _ _ _ => True) callerProgram
                (GeneratedRuntime (ImportRuntimeLayer.interface tagByte.certified.program tagImports)
                  callerProgram dispatcherIds)
                dispatcherIds call.fundef call.parameterTypes
                (ModuleResultTyped [tagByte.certified.declaration] call.name) values state finalState
                result :=
  ImportTarget.elim_check tagTarget_check fun call named _ _ _ _ =>
    ⟨call, named, tagByte_importCallsRefine.fundefCalls call⟩

end

/-- info: #assert_axioms: checked 21, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms tagExternal tagSignature tagExternal_eq tagExternals tagImports_excludesOn
  calleeCallsRefine tagByte_importCallsRefine tagByte_fundefCallRunAt not_importCall_unlisted tagLet
  callTag_value tagTarget tagTarget_check tagTarget_check_caller initializeConvention
  initializeExternal initialize_mem wrongExternals wrongTarget wrongTarget_check tagImportCall

end CertiLeanTest.Certify.LinkImportCall
