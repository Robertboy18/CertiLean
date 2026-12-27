/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.FilteredInput
public import CertiLean.Contract.Runtime.CalledExternals
public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Entry
public import CertiLean.EndToEnd.EntryCheck.Callees
public import CertiLean.EndToEnd.EntryCheck.Render
public import CertiLean.EndToEnd.NameIndex

import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Types
import all Lean.Expr

/-!
# A Boolean check of the entry run of a function of the closed fragments or of a module (every program)

**Scope.** The functions this check covers are the functions of a pipeline evaluation whose
checks pass, with scalar arguments and a scalar result at any C return type whose cast to `int`
gives the exit word (an integer type, or `long` for a `UInt64` or `USize` result, whose low 32
bits are the word), on two routes (`Route`):

* the closed fragments (`Route.fragment`): a body in `Fragment.return`, `Fragment.straightLine`
  or `Fragment.casesLine`, with no runtime call and no call of another function;
* the module route (`Route.module`): a body that calls the functions of its module (the members
  that a `ModuleCertificate` names, the input among them) and the header-row externs that it
  names (the `lean.h` functions of `UIntHeaderClight.definitions`, its links), each of whose
  bodies the body validator certifies under its witness at every runtime interface
  (`Calls.calleesCheck`), with no call of an external function in the closure of the call
  (`Calls.closedCheck`).

**The certificate is data** (`Certificate`): a recording, the flags `inlineClosure` and
`filtered`, an index and a route (a fragment, or a module certificate: the index of each
function of the module in the evaluation with the witness of its body, the fuel of the
readback of the input's declaration, and the names of its links), with no proof field.
`check input callee entry function arguments result word c` is one Boolean. It holds when

* the pipeline evaluates on the recording of `c` under `Config.lp64With inlineClosure`
  (`evaluate`, which gives `Evaluation.Valid` by `evaluate_valid`, and with it the rendering
  equation `render_eq` at every module, `Render.render_eq_of_valid`), the checks that `evaluate`
  does not compute pass
  (`Evaluation.globalsCheck`, or `Evaluation.definedGlobalsTest` when `filtered`, computed on the
  identifiers as `Evaluation.globalsCheckWithoutNumbers` and
  `Evaluation.definedGlobalsTestWithoutNumbers`, equal to them: no number computed from a name)
  and the index is below the number of definitions: `inputOf` builds the pipeline input
  `Closing.Input` from them;
* `routeCheckAt` holds at that input and the route of `c`. At a fragment it is `inputCheckAt`
  at that input and the fragment, that is:
  * the input passes `Closing.Input.check` at the fragment, computed as
    `Closing.Input.checkWithoutNumbers` (`CertiLean/EndToEnd/NameIndex.lean`: the distinctness
    checks over the names themselves, with no number computed from a name; equal to it by
    `Closing.Input.checkWithoutNumbers_eq`);
  * the impure types of the parameters of the function are those of `arguments` (`typedCheck`,
    by the names of the constants);
  * the body run from the parameters holding `arguments` (`run`, `entryState`) returns `result`
    (`runCheck`);
  * the lowered definitions name the function at its identifier (`memberCheck`);
  * `entry` names no definition of the program, the Clight parameter types are the
    `scalarCType` of `arguments`, and the cast of the Clight value of `result` from the return
    type to `int` (the cast of the entry's `return`, which reads no memory: `cast_toInt_eq`) is
    the 32-bit integer `word` (`wordCheck`).

  At the module route it is `moduleCheck` with the last four checks above (`typedCheck`,
  `memberCheck`, the entry name and parameter types, `wordCheck`): the index of the input is
  among the entries of the module certificate, its body is code, the closure check
  `Calls.closedCheck` and the entry check `Closing.Input.entryCheck` hold at it, the bodies of
  the module have lexically scoped join points (`Source.Claim.bodiesScopedCheck`), no member is
  named by a modeled extern, the readback of the input's declaration answers the call on
  `arguments` with `result` (`Calls.readbackCheck`), and `Calls.calleesCheck` holds at the
  entries and the call table `moduleTargets` of the links and the members;
* `input`, `callee` and `function` are the program input, the identifier and the Clight
  function of the input.

`checkAt entry arguments result word c` is the same check without the last item: it decides no
equality of a program input, an identifier or a function given from outside (a Clight program
names its external functions by strings). `checkAt_sound` states the run at the target of the
certificate, the program input, identifier and function of its pipeline input
(`Certificate.target?`), from the premise `c.target? = some (input, callee, function)`, which a
consumer proves by conversion instead of evaluating the decision. `check_eq`: `check` is
`checkAt` and the decision of that premise, at every input and every certificate. At a fragment
route, `check` is `inputCheck` at the pipeline input and the fragment.

`check_sound` proves, from `check … = true` and with no other premise, that every checked
program whose input is `input` with the entry `callEntry callee temp function arguments`
appended as `main` runs, at every runtime interface, from every initial state by the Clight steps
of `clightModel` to a final state with the word `word` (`RunsToFinal` at the entry with these
fields). The proof
gives `Returns` at either route (`of_routeCheckAt`): at a fragment `of_inputCheckAt`, from
`Closing.Input.checkWithoutNumbers_eq`, `Closing.Input.of_check` and `Closing.Input.returns`; at
the module route `returns_of_moduleCheck`, which is `Calls.returns_of_calleesCheck`, whose
premise that every member of the module is a ready callee (`ReadyCallee`) at every runtime
interface is `Calls.calleesCheck` (`Calls.callees_of_calleesCheck`): no premise about a runtime
interface is left. `runs_of_returns` then composes `Closing.Input.function_mem`,
`Program.Certificate.definitionNamesNodup`, `entryProgram_runs_atCalls_of_cast` and
`CheckedProgram.eq_of_input` (`checkAt_sound`, and by `check_eq` `check_sound`); it holds at
every certificate, not one program. `of_check` gives the same facts at a certificate whose
pipeline input is known, for the call route (`Calls.check_of_entryCheck`).

The equalities of Clight types, functions and program inputs that `check` decides use the
`DecidableEq` instances derived below for the Clight syntax.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-! ## Decidable equality of the Clight syntax

`CType` is a nested inductive type (`function` takes a `List CType`), for which Lean derives no
`DecidableEq`. The instance of `EmitC/Surface.lean` compares by a function defined by
well-founded recursion, which the kernel does not reduce, so `decide` cannot use it.
`decEqCType` decides by `Source.Claim.typeBeq`, a structural comparison
(`Source.Claim.eq_of_typeBeq`, `typeBeq_self`), and is the local instance from which the
instances of the other Clight syntax are derived below (those of `ExternalType`, `LowType`,
`MemoryChunk`, `Signature`, `ExternalFunction` and `StructOrUnion` are derived in
`Concrete/Link.lean`). -/

/-- Decidable equality of Clight types by the structural comparison `Source.Claim.typeBeq`,
which the kernel reduces. -/
@[instance_reducible] def decEqCType : DecidableEq CType := fun left right =>
  match same : CertiLean.Source.Claim.typeBeq left right with
  | true => isTrue (CertiLean.Source.Claim.eq_of_typeBeq same)
  | false => isFalse fun equal => by
      subst equal
      rw [typeBeq_self] at same
      contradiction

attribute [local instance high] decEqCType

deriving instance DecidableEq for UnaryOperation
deriving instance DecidableEq for BinaryOperation
deriving instance DecidableEq for Expr
deriving instance DecidableEq for Statement
deriving instance DecidableEq for Function
deriving instance DecidableEq for Fundef
deriving instance DecidableEq for InitData
deriving instance DecidableEq for GlobVar
deriving instance DecidableEq for GlobDef
deriving instance DecidableEq for Member
deriving instance DecidableEq for CompositeDefinition
deriving instance DecidableEq for ProgramInput

end CertiLean.CompCert.V318.Clight

namespace CertiLean.EndToEnd.EntryCheck

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

/-- The certificate of `inputCheck`: the checked pipeline input of the function and the fragment
of its body. -/
structure InputCertificate where
  /-- The function of a checked pipeline evaluation. -/
  input : Closing.Input
  /-- The closed fragment of its body. -/
  fragment : Fragment

/-- The name of the constant that is the impure LCNF type of a scalar (`Scalar.impureType`). -/
def typeName : CertiLean.Runtime.Scalar → Name
  | .uint8 _ => ``UInt8
  | .uint16 _ => ``UInt16
  | .uint32 _ => ``UInt32
  | .uint64 _ => ``UInt64
  | .usize _ => ``USize
  | .floatBits _ => ``Float
  | .float32Bits _ => ``Float32

/-- The impure type of a scalar is the constant `typeName` with no universe level. -/
theorem impureType_eq (scalar : CertiLean.Runtime.Scalar) :
    scalar.impureType = .const (typeName scalar) [] := by
  cases scalar <;> rfl

set_option backward.match.sparseCases false in
/-- Whether the impure type `type` is the constant `typeName scalar` with no universe level.
The names are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesEq`). -/
def typeCheck (scalar : CertiLean.Runtime.Scalar) : Lean.Expr → Bool
  | .const name [] => EmitC.Utf8.Name.bytesEq name (typeName scalar)
  | _ => false

/-- `typeCheck scalar type = true` gives `scalar.impureType = type`. -/
theorem of_typeCheck {scalar : CertiLean.Runtime.Scalar} {type : Lean.Expr}
    (checked : typeCheck scalar type = true) : scalar.impureType = type := by
  unfold typeCheck at checked
  split at checked
  next name => rw [impureType_eq, EmitC.Utf8.Name.bytesEq_iff.mp checked]
  next => cases checked

/-- Whether the impure types of `parameters` are, in order, those of `arguments`. -/
def typedCheck : List CertiLean.Runtime.Scalar → List (Param .impure) → Bool
  | [], [] => true
  | argument :: arguments, parameter :: parameters =>
      typeCheck argument parameter.type && typedCheck arguments parameters
  | _, _ => false

/-- `typedCheck arguments parameters = true` gives that the impure types of `arguments` are, in
order, the types of `parameters`. -/
theorem of_typedCheck :
    ∀ {arguments : List CertiLean.Runtime.Scalar} {parameters : List (Param .impure)},
      typedCheck arguments parameters = true →
        arguments.map CertiLean.Runtime.Scalar.impureType = parameters.map (·.type)
  | [], [], _ => rfl
  | _ :: _, _ :: _, checked => by
      simp only [typedCheck, Bool.and_eq_true] at checked
      simp only [List.map_cons, of_typeCheck checked.1, of_typedCheck checked.2]
  | [], _ :: _, checked => by cases checked
  | _ :: _, [], checked => by cases checked

/-- Whether the body of `input` run from its parameters holding `arguments` returns the scalar
`result`. -/
def runCheck (input : Closing.Input) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) : Bool :=
  match run (entryState input.parameters arguments) input.code with
  | some (.scalar value, _) => decide (value = result)
  | _ => false

/-- `runCheck input arguments result = true` gives that the run of the code of `input` from the
entry state of its parameters at `arguments` returns `.scalar result` in some final state. -/
theorem of_runCheck {input : Closing.Input} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} (checked : runCheck input arguments result = true) :
    ∃ finalState, run (entryState input.parameters arguments) input.code =
      some (.scalar result, finalState) := by
  unfold runCheck at checked
  split at checked
  next value finalState ran => exact ⟨finalState, of_decide_eq_true checked ▸ ran⟩
  next => cases checked

/-- Whether the lowered definitions of `input` define its identifier as its function. -/
def memberCheck (input : Closing.Input) : Bool :=
  decide (input.evaluation.lowered.definitions.lookup input.identifier =
    some (.function (.internal input.function)))

/-- The cast of a Clight value from `source` to `int` (`Scalar.cast` to `.int .i32 .signed`, the
cast of the entry's `return`) reads neither the composite environment nor the memory: no cast
class to `int` is a cast to `_Bool`, the only class that tests a pointer in the memory. -/
theorem cast_toInt_eq {Memory Memory' : Type} (context : Scalar.Context Memory)
    (context' : Scalar.Context Memory') (value : Value) (source : Clight.CType)
    (memory : Memory) (memory' : Memory') :
    Scalar.cast context value source (.int .i32 .signed Clight.noAttr) memory =
      Scalar.cast context' value source (.int .i32 .signed Clight.noAttr) memory' := by
  unfold Scalar.cast classifyCast
  rcases source with _ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ <;> simp

/-- The scalar context of the casts that `wordCheck` decides: no composite and no valid pointer,
at the memory `()`; by `cast_toInt_eq` a cast to `int` at it is the cast at every context and
memory. -/
def wordContext : Scalar.Context Unit where
  composites := CompositeEnvironment.empty
  validPointer := fun _ _ _ => false

/-- Whether the cast of the Clight value of `result` from the return type of `function` to `int`
(the cast of the entry's `return`) is the 32-bit integer `word`: the value itself at an integer
return type, its low 32 bits (`Word64.toInt`) at a `long` or pointer return type (the C type of
a UInt64 or USize result), and the converted value at a floating-point return type. The cast is
decided at `wordContext`. -/
def wordCheck (function : Clight.Function) (result : CertiLean.Runtime.Scalar)
    (word : UInt32) : Bool :=
  decide (Scalar.cast wordContext (scalarValue result) function.returnType
    (.int .i32 .signed Clight.noAttr) () = some (.int word))

/-- `wordCheck` gives the cast of the entry's `return` at every composite environment and every
memory: the premise `converted` of `entryProgram_runs_atCalls_of_cast`. -/
theorem of_wordCheck {function : Clight.Function} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} (checked : wordCheck function result word = true)
    (composites : CompositeEnvironment) (memory : Memory.State) :
    Scalar.cast (Memory.scalarContext composites) (scalarValue result) function.returnType
      (.int .i32 .signed Clight.noAttr) memory = some (.int word) :=
  (cast_toInt_eq _ wordContext _ _ memory ()).trans (of_decide_eq_true checked)

/-- **The check of the entry run at a pipeline input, at the certificate's own program.** The
certificate passes `Closing.Input.check` at its fragment (computed as
`Closing.Input.checkWithoutNumbers`, equal to it: no number computed from a name), its parameters
take `arguments`, its body returns `result` on them, its lowered definitions define its function,
`entry` names no definition of its program, the Clight parameter types are those of `arguments`,
and the cast of `result` from its return type to `int` is `word`. It decides no equality of a
program input, an identifier or a Clight function given from outside: `inputCheckAt_sound` states
the entry run at the program input, the identifier and the function of the certificate. -/
noncomputable def inputCheckAt (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : InputCertificate) :
    Bool :=
  certificate.input.checkWithoutNumbers certificate.fragment &&
    typedCheck arguments certificate.input.parameters &&
    runCheck certificate.input arguments result &&
    memberCheck certificate.input &&
    decide (entry ∉ certificate.input.program.input.definitions.map Prod.fst) &&
    decide (certificate.input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
    wordCheck certificate.input.function result word

/-- **The check of the entry run at a pipeline input.** `inputCheckAt` holds, and `input`,
`callee` and `function` are the program input, the identifier and the function of the
certificate. -/
noncomputable def inputCheck (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : InputCertificate) :
    Bool :=
  inputCheckAt entry arguments result word certificate &&
    decide (input = certificate.input.program.input) &&
    decide (callee = certificate.input.identifier) &&
    decide (function = certificate.input.function)

/-- **The entry run from the return of the function (every program).** If the call of the
function of `input` on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`), the lowered definitions of `input` define its function (`memberCheck`), `entry`
names no definition of its program, the Clight parameter types are those of `arguments`, and the
cast of `result` from the return type to `int` is `word` (`wordCheck`), then every checked
program whose input is the program input of `input` with the entry
`callEntry input.identifier temp input.function arguments` appended as `main`
(`zeroParameterProgram`) runs at every runtime interface from every initial state by the Clight
steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`RunsToFinal`): `entryProgram_runs_atCalls_of_cast`. -/
theorem runs_of_returns {input : Closing.Input} {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} (returns : Returns input.program input.function arguments result)
    (member : memberCheck input = true)
    (fresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : wordCheck input.function result word = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input.program.input entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  intro program programInput runtime
  cases CheckedProgram.eq_of_input (right := entryProgram input.program entry
    (callEntry input.identifier temp input.function arguments)) programInput
  exact entryProgram_runs_atCalls_of_cast
    ((returns_iff_forall_returnsAt.1 returns runtime).atCalls)
    (input.function_mem (of_decide_eq_true member))
    (Program.Certificate.definitionNamesNodup input.programCertificate)
    fresh parameterTypes (of_wordCheck wordChecked _)

/-- **What `inputCheckAt` gives (every certificate).** The call of the function of the
certificate's input on the Clight values of `arguments` returns the Clight value of `result`
(`Returns`, by `Closing.Input.returns` at the fragment), and the member, entry-name,
parameter-type and word premises of `runs_of_returns` hold. -/
theorem of_inputCheckAt {entry : Clight.Ident} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : InputCertificate}
    (checked : inputCheckAt entry arguments result word certificate = true) :
    Returns certificate.input.program certificate.input.function arguments result ∧
      memberCheck certificate.input = true ∧
      entry ∉ certificate.input.program.input.definitions.map Prod.fst ∧
      certificate.input.function.parameters.map Prod.snd = arguments.map scalarCType ∧
      wordCheck certificate.input.function result word = true := by
  simp only [inputCheckAt, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨fragmentChecked, typed⟩, ran⟩, member⟩, fresh⟩, parameterTypes⟩, wordChecked⟩ :=
    checked
  obtain ⟨finalState, ran⟩ := of_runCheck ran
  exact ⟨certificate.input.returns
      (Closing.Input.of_check (input := certificate.input)
        ((Closing.Input.checkWithoutNumbers_eq _ _).symm.trans fragmentChecked))
      (of_typedCheck typed) ran,
    member, of_decide_eq_true fresh, of_decide_eq_true parameterTypes, wordChecked⟩

/-- **Soundness of the check at a pipeline input, at the certificate's program (every
certificate).** If `inputCheckAt` holds, then every checked program whose input is the program
input of the certificate with the entry `callEntry identifier temp function arguments` at the
identifier and the function of the certificate appended as `main` (`zeroParameterProgram`) runs
at every runtime interface from every initial state by the Clight steps of `clightModel` at
`Clight1FunctionEntry` to a final state with result `word` (`RunsToFinal`). No premise but the
check. -/
theorem inputCheckAt_sound {entry temp : Clight.Ident}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {word : UInt32} {certificate : InputCertificate}
    (checked : inputCheckAt entry arguments result word certificate = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram certificate.input.program.input entry
        (callEntry certificate.input.identifier temp certificate.input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  obtain ⟨returns, member, fresh, parameterTypes, wordChecked⟩ := of_inputCheckAt checked
  exact runs_of_returns returns member fresh parameterTypes wordChecked

/-- **Soundness of the check at a pipeline input (every certificate).** If `inputCheck` holds,
then every checked program whose input is `input` with the entry
`callEntry callee temp function arguments` appended as `main` (`zeroParameterProgram`) runs at
every runtime interface from every initial state by the Clight steps of `clightModel` at
`Clight1FunctionEntry` to a final state with result `word` (`RunsToFinal` at the entry with these
fields). No premise but the check: a corollary of `inputCheckAt_sound`. -/
theorem inputCheck_sound {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : InputCertificate}
    (checked : inputCheck input callee entry function arguments result word certificate = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  simp only [inputCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨checked, inputEq⟩, calleeEq⟩, functionEq⟩ := checked
  cases of_decide_eq_true inputEq
  cases of_decide_eq_true calleeEq
  cases of_decide_eq_true functionEq
  exact inputCheckAt_sound checked

end CertiLean.EndToEnd.EntryCheck

namespace CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

section Closed

open CertiLean.Source.Claim (calleesOf callsClosedCheck calledCallee CalledExternals
  DefinedFunctions externalCallsClosed_of_callsClosedCheck)

/-! ## The closure of a body with calls: the set `S` of the internal functions it reaches

The closure check `closedCheck` of the module route (`moduleCheck`) and of the call route
(`EntryCheck/Calls.lean`): the internal functions that a call of the function of a pipeline
input reaches are closed under calls, and none of their bodies calls an external function. -/

/-- Whether `program` defines `identifier` as an internal function. -/
def internalAt (program : CheckedProgram) (identifier : Clight.Ident) : Bool :=
  match program.input.definitions.lookup identifier with
  | some (.function (.internal _)) => true
  | _ => false

/-- One round of the closure under calls: `functions`, then each callee identifier of the bodies
of the internal functions that `program` defines at `functions` (`calleesOf`) that `program`
defines as an internal function (`internalAt`) and that is not there yet, in order. -/
def closureStep (program : CheckedProgram) (functions : List Clight.Ident) :
    List Clight.Ident :=
  (calleesOf program functions).foldl (fun found identifier =>
    if internalAt program identifier && !found.contains identifier then found ++ [identifier]
    else found) functions

/-- At most `rounds` rounds of `closureStep` from `functions`, up to a round that adds nothing. -/
def closureFrom (program : CheckedProgram) : Nat → List Clight.Ident → List Clight.Ident
  | 0, functions => functions
  | rounds + 1, functions =>
    if (closureStep program functions).length = functions.length then functions
    else closureFrom program rounds (closureStep program functions)

/-- **The internal functions that a call of `identifier` reaches**: the identifiers from
`[identifier]` by one round of `closureStep` per definition of `program`. The closure check
(`closedCheck`) does not trust this computation: it checks that the result is closed. -/
def callClosure (program : CheckedProgram) (identifier : Clight.Ident) : List Clight.Ident :=
  closureFrom program program.input.definitions.length [identifier]

/-- **The closure check of a pipeline input.** The identifiers `S` of `callClosure` from the
identifier of `input` in its program hold that identifier, the program defines it as the
function of `input`, every identifier of `S` defines an internal function whose body calls only
direct calls of the identifiers of `S` at the types of their definitions and whose parameters
and locals avoid its callees (`callsClosedCheck`), and every callee identifier of these bodies
is an internal function of the program (`internalAt`: no external function is called). A
computation on the certificate, no run. -/
noncomputable def closedCheck (input : Closing.Input) : Bool :=
  (callClosure input.program input.identifier).contains input.identifier &&
    decide (input.program.input.definitions.lookup input.identifier =
      some (.function (.internal input.function))) &&
    callsClosedCheck input.program (callClosure input.program input.identifier) &&
    (calleesOf input.program (callClosure input.program input.identifier)).all
      (internalAt input.program)

/-- **`ExternalCallsClosed` at the closure of a pipeline input.** When `closedCheck` holds, the
internal functions at the identifiers of `callClosure` are closed under calls into themselves
and into the external functions their bodies call (`CalledExternals`), at every runtime
interface (`externalCallsClosed_of_callsClosedCheck`). -/
theorem externalCallsClosed_of_closedCheck {input : Closing.Input}
    {runtime : Concrete.Runtime.Interface} (closed : closedCheck input = true) :
    ClightSemantics.ExternalCallsClosed (clightModel input.program runtime)
      (Laws.Clight1FunctionEntry input.program runtime)
      (DefinedFunctions input.program (callClosure input.program input.identifier))
      (CalledExternals input.program (callClosure input.program input.identifier))
      (calledCallee input.program (callClosure input.program input.identifier)) := by
  simp only [closedCheck, Bool.and_eq_true] at closed
  exact externalCallsClosed_of_callsClosedCheck
    (Program.Certificate.definitionNamesNodup input.programCertificate) closed.1.2

/-- When `closedCheck` holds, the bodies of the closure call no external function: every callee
identifier is an internal function of the program, so `CalledExternals` is empty. -/
theorem not_calledExternals_of_closedCheck {input : Closing.Input}
    (closed : closedCheck input = true) {external : Clight.ExternalFunction} :
    ¬ CalledExternals input.program (callClosure input.program input.identifier) external := by
  rintro ⟨identifier, member, argumentTypes, resultType, convention, found⟩
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at closed
  have internal := closed.2 identifier member
  simp [internalAt, found] at internal

end Closed

end CertiLean.EndToEnd.EntryCheck.Calls

namespace CertiLean.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

section ModuleReturns

/-! ## The return of a function whose body calls the functions of its module

`Closing.Input.returns` gives `Returns` for the bodies of the closed fragments (`Fragment`), which
make no call. A body that calls other functions of its C file returns by the module route
(`EndToEnd/Closing/Module.lean`), stated here over the inputs `members` of the functions of one
evaluation (the module `moduleDecls members`), at every runtime interface.

* `returns_of_moduleReadback`: let `links` be extern links (`Header.ExternLink`, such as the
  table bodies of `lean.h` functions), every member be a `ReadyCallee` of the module at the
  function map `Closing.moduleLinkedFunctions members links` at every runtime interface
  (`callees`), no member be named by a modeled extern, the input be a member with a body that
  this map maps to its function, the closure check
  `closedCheck` and the entry check hold at the input, the bodies of the module have lexically
  scoped join points (`Source.Claim.bodiesScopedCheck`), and `arguments` have the parameter types
  of the input. If the readback denotation of its declaration under the closed summaries of the
  module answers the call on `arguments` from the empty state with the scalar `result` at some
  fuel (`ModuleReadback`, decided by `readbackCheck`), the call of the input's function on the
  Clight values of `arguments` returns the Clight value of `result` (`Returns`). At every runtime
  interface: `Closing.moduleCallRefines_linked_at` at the links, then
  `Source.Claim.totalCorrect_of_closedBody` over the closure of `closedCheck`
  (`externalCallsClosed_of_closedCheck`), then `Returns.of_forall_totalCorrect`.
* `runs_of_moduleReadback`: with the member and word checks, an entry name that no definition of
  the program has, and Clight parameter types that are those of `arguments`, the entry run
  `RunsToFinal` (`EntryCheck.runs_of_returns`).
* `returns_of_calleesCheck` and `runs_of_calleesCheck`: the two theorems with the Boolean check
  `calleesCheck` (`EntryCheck/Callees.lean`) over a call table at the linked map in place of the
  premise `callees` and of the lookup, at the members `input.membersAt (entries.map Prod.fst)` of
  the evaluation of `input`. `EntryCheck.moduleCheck` decides the premises of
  `returns_of_calleesCheck` but the parameter types, at the links `Calls.moduleLinks` of the names
  of its certificate (extern links by `Calls.moduleLinks_linked`). -/

/-- The readback equation of the input `input` of the module of `members` at the fuel `n`: the
denotation of its declaration under the closed summaries of the module answers the call on the
scalars `arguments` from the empty state with the scalar `result`. -/
def ModuleReadback (members : List Closing.Input) (input : Closing.Input) (n : Nat)
    (arguments : List CertiLean.Runtime.Scalar) (result : CertiLean.Runtime.Scalar) : Prop :=
  (Source.Readback.declDenote
      (Source.Readback.closedSummaries (moduleDecls members)
        (Source.Claim.closeCallsSummaries (moduleDecls members)) Source.Model.enter
        Source.Model.leave n)
      Source.Model.enter Source.Model.leave input.declaration (arguments.map .scalar)
      CertiLean.Runtime.State.empty).map Prod.snd = some (.scalar result)

/-- Whether the readback equation `ModuleReadback` holds at the fuel `n`: the denotation of the
declaration of `input` under the closed summaries of the module of `members` answers the call on
the scalars `arguments` from the empty state with the scalar `result`. A kernel computation. -/
noncomputable def readbackCheck (members : List Closing.Input) (input : Closing.Input) (n : Nat)
    (arguments : List CertiLean.Runtime.Scalar) (result : CertiLean.Runtime.Scalar) : Bool :=
  match (Source.Readback.declDenote
      (Source.Readback.closedSummaries (moduleDecls members)
        (Source.Claim.closeCallsSummaries (moduleDecls members)) Source.Model.enter
        Source.Model.leave n)
      Source.Model.enter Source.Model.leave input.declaration (arguments.map .scalar)
      CertiLean.Runtime.State.empty).map Prod.snd with
  | some (.scalar value) => decide (value = result)
  | _ => false

/-- `readbackCheck` gives the readback equation `ModuleReadback`. -/
theorem of_readbackCheck {members : List Closing.Input} {input : Closing.Input} {n : Nat}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (checked : readbackCheck members input n arguments result = true) :
    ModuleReadback members input n arguments result := by
  unfold readbackCheck at checked
  unfold ModuleReadback
  split at checked
  next value computed => rw [computed, of_decide_eq_true checked]
  next => cases checked

/-- Parameters of the types of scalar arguments are not void. -/
theorem nonvoid_of_scalars :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Scalar},
      arguments.map CertiLean.Runtime.Scalar.impureType = parameters.map (·.type) →
        parameters.all (fun parameter => !parameter.type.isVoid) = true
  | [], _, _ => rfl
  | _ :: _, [], typed => by simp at typed
  | _ :: _, argument :: _, typed => by
      simp only [List.map_cons, List.cons.injEq] at typed
      obtain ⟨head, tail⟩ := typed
      rw [List.all_cons, ← head, nonvoid_of_scalars tail, Bool.and_true]
      cases argument <;> rfl

/-- **The call of a function of a module returns the value of its readback (every runtime
interface, every list of extern links).** Let every link of `links` be an extern link
(`linked`: a header-row table body or a conversion, `Header.ExternLink`), every member of
`members` be a `ReadyCallee` of the module `moduleDecls members` at the function map
`Closing.moduleLinkedFunctions members links` of the module linked with `links`, at every runtime
interface (`callees`), no member be named by a modeled extern (`notExtern`), the input `input` be
a member with a body that the function map maps to its function, `closedCheck` and the entry
check hold at `input`, the bodies of the module have lexically scoped join points, and
`arguments` have the parameter types of `input`. If the readback equation holds at some fuel
(`ModuleReadback`), the call of the input's function on the Clight values of `arguments` returns
the Clight value of `result` from every memory and continuation of every runtime interface
(`Returns`). -/
theorem returns_of_moduleReadback {input : Closing.Input} {members : List Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ runtime : Concrete.Runtime.Interface, ∀ member ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program runtime projectionIds
        (moduleDecls members)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (moduleDecls members)))
        (Closing.moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (mem : input ∈ members) (isCode : input.isCode = true)
    (lookup :
      Closing.moduleLinkedFunctions members links input.declaration.name = some input.function)
    (closed : closedCheck input = true)
    (joins : Source.Claim.bodiesScopedCheck (moduleDecls members) = true)
    (entryChecked : input.entryCheck = true)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type))
    {n : Nat} (readback : ModuleReadback members input n arguments result) :
    Returns input.program input.function arguments result := by
  have parts := closed
  simp only [closedCheck, Bool.and_eq_true] at parts
  have defined : Source.Claim.DefinedFunctions input.program
      (callClosure input.program input.identifier) input.function :=
    ⟨input.identifier, by simpa using parts.1.1.1, of_decide_eq_true parts.1.1.2⟩
  have value := input.value_of_isCode isCode
  refine Returns.of_forall_totalCorrect (A := Unit) (B := Unit) (enc := fun _ => arguments)
    (res := fun _ => result) (inj := fun a a' _ => by cases a; cases a'; rfl) (f := fun _ => ())
    (fun runtime => ?_) ()
  have refines : ModuleCallRefinesAt input.program runtime projectionIds (moduleDecls members)
      input.function input.declaration input.code :=
    Closing.moduleCallRefines_linked_at links linked runtime projectionIds (callees runtime)
      notExtern mem value lookup
  exact Source.Claim.totalCorrect_of_closedBody (projectionIds := projectionIds)
    (refines.allArguments (nonvoid_of_scalars typed))
    (List.mem_map_of_mem mem) value (externalCallsClosed_of_closedCheck closed)
    (fun h => absurd h (not_calledExternals_of_closedCheck closed)) defined
    (Source.Claim.joinsScoped_of_bodiesScopedCheck joins) (fun b b' _ => by cases b; cases b'; rfl)
    (fun _ => parametersTyped_of_scalars typed)
    (fun _ _ => Source.Claim.argumentsCasted_of_entryCheck input entryChecked typed)
    (fun _ => ⟨n, readback⟩)

/-- **The entry run of a function of a module (every program, every list of extern links).** The
premises of `returns_of_moduleReadback`, the member and word checks of `EntryCheck.inputCheckAt`
at `input`, an entry name `entry` that no definition of the program has, and Clight parameter
types that are those of `arguments`: every checked program whose input is the program input of
`input` with the entry `callEntry input.identifier temp input.function arguments` appended as
`main` (`zeroParameterProgram`) runs at every runtime interface from every initial state to a
final state with result `word` (`RunsToFinal`), as `EntryCheck.inputCheckAt_sound` states for
the closed fragments. -/
theorem runs_of_moduleReadback {input : Closing.Input} {members : List Closing.Input}
    {projectionIds : ProjectionHeaderClight.Identifiers} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ runtime : Concrete.Runtime.Interface, ∀ member ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program runtime projectionIds
        (moduleDecls members)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (moduleDecls members)))
        (Closing.moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (mem : input ∈ members) (isCode : input.isCode = true)
    (lookup :
      Closing.moduleLinkedFunctions members links input.declaration.name = some input.function)
    (closed : closedCheck input = true)
    (joins : Source.Claim.bodiesScopedCheck (moduleDecls members) = true)
    (entryChecked : input.entryCheck = true)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type))
    {n : Nat} (readback : ModuleReadback members input n arguments result)
    {entry temp : Clight.Ident} {word : UInt32}
    (member : EntryCheck.memberCheck input = true)
    (fresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input.program.input entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  EntryCheck.runs_of_returns
    (returns_of_moduleReadback linked callees notExtern mem isCode lookup closed joins
      entryChecked typed readback)
    member fresh parameterTypes wordChecked

/-- **`returns_of_moduleReadback` with the Boolean check of the callees.** The members of the
module are the inputs `input.membersAt (entries.map Prod.fst)` of the evaluation of `input`, and
`calleesCheck` holds at them over a call table at the function map of the module linked with the
extern links `links` (`callees`) in place of the premise that every member is a `ReadyCallee` at
every runtime interface (`callees_of_calleesCheck`) and of the lookup of the input
(`Closing.moduleLinkedFunctions_of_mem`). The index of the input is among the entries (`mem`).
The other premises are those of `returns_of_moduleReadback`. -/
theorem returns_of_calleesCheck {input : Closing.Input} {entries : List (Nat × BodyWitness)}
    {links : List (Name × Clight.Function)}
    {targets :
      List (CallTarget input.program
        (Closing.moduleLinkedFunctions (input.membersAt (entries.map Prod.fst)) links))}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : calleesCheck input entries targets = true)
    (notExtern :
      ∀ member ∈ input.membersAt (entries.map Prod.fst),
        member.declaration.name ∉ Source.primNames)
    (mem : input.index ∈ entries.map Prod.fst) (isCode : input.isCode = true)
    (closed : closedCheck input = true)
    (joins :
      Source.Claim.bodiesScopedCheck (moduleDecls (input.membersAt (entries.map Prod.fst))) = true)
    (entryChecked : input.entryCheck = true)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type))
    {n : Nat}
    (readback : ModuleReadback (input.membersAt (entries.map Prod.fst)) input n arguments result) :
    Returns input.program input.function arguments result :=
  returns_of_moduleReadback (projectionIds := dispatcherIds)
    linked
    (fun runtime => callees_of_calleesCheck callees
      (fun _ member => Closing.moduleLinkedFunctions_of_mem links (nodup_of_calleesCheck callees)
        member)
      runtime dispatcherIds) notExtern
    (Closing.Input.self_mem_membersAt mem) isCode
    (Closing.moduleLinkedFunctions_of_mem links (nodup_of_calleesCheck callees)
      (Closing.Input.self_mem_membersAt mem))
    closed joins entryChecked typed readback

/-- **`runs_of_moduleReadback` with the Boolean check of the callees.** The premises of
`returns_of_calleesCheck` and the member, entry-name, parameter-type and word premises of
`runs_of_moduleReadback` give the entry run `RunsToFinal` at every runtime interface. -/
theorem runs_of_calleesCheck {input : Closing.Input} {entries : List (Nat × BodyWitness)}
    {links : List (Name × Clight.Function)}
    {targets :
      List (CallTarget input.program
        (Closing.moduleLinkedFunctions (input.membersAt (entries.map Prod.fst)) links))}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : calleesCheck input entries targets = true)
    (notExtern :
      ∀ member ∈ input.membersAt (entries.map Prod.fst),
        member.declaration.name ∉ Source.primNames)
    (mem : input.index ∈ entries.map Prod.fst) (isCode : input.isCode = true)
    (closed : closedCheck input = true)
    (joins :
      Source.Claim.bodiesScopedCheck (moduleDecls (input.membersAt (entries.map Prod.fst))) = true)
    (entryChecked : input.entryCheck = true)
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type))
    {n : Nat}
    (readback : ModuleReadback (input.membersAt (entries.map Prod.fst)) input n arguments result)
    {entry temp : Clight.Ident} {word : UInt32}
    (member : EntryCheck.memberCheck input = true)
    (fresh : entry ∉ input.program.input.definitions.map Prod.fst)
    (parameterTypes : input.function.parameters.map Prod.snd = arguments.map scalarCType)
    (wordChecked : EntryCheck.wordCheck input.function result word = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input.program.input entry
        (callEntry input.identifier temp input.function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word :=
  runs_of_moduleReadback (projectionIds := dispatcherIds)
    linked
    (fun runtime => callees_of_calleesCheck callees
      (fun _ member => Closing.moduleLinkedFunctions_of_mem links (nodup_of_calleesCheck callees)
        member)
      runtime dispatcherIds) notExtern
    (Closing.Input.self_mem_membersAt mem) isCode
    (Closing.moduleLinkedFunctions_of_mem links (nodup_of_calleesCheck callees)
      (Closing.Input.self_mem_membersAt mem))
    closed joins entryChecked typed readback member fresh parameterTypes wordChecked

end ModuleReturns

end CertiLean.EndToEnd.EntryCheck.Calls

namespace CertiLean.EndToEnd.EntryCheck

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

/-! ## The module route: the check of a body that calls the functions of its module

A body that calls other functions of its C file is in no closed fragment. Its certificate is a
`ModuleCertificate` (plain data): the indices of the functions of the module in the evaluation,
each with the witness of the body validator of its body, the fuel of the readback of the
input's declaration, and the names of the header-row externs that the bodies call (the links:
`lean.h` functions, such as `UInt32.add`, whose table bodies the lowered file defines).
`moduleCheck` decides every premise of `Calls.returns_of_calleesCheck` but the parameter types
(which `typedCheck` decides), with the call table of the module computed from the links and the
members (`moduleTargets`) at the module linked with the table bodies of the links
(`Calls.moduleLinks`, extern links by `Calls.moduleLinks_linked`), and `returns_of_moduleCheck`
gives `Returns`. The
`ReadyCallee` premise of the module route (`callees` of `Calls.returns_of_moduleReadback`, that
every member is a ready callee at every runtime interface) is discharged by `Calls.calleesCheck`
(`Calls.callees_of_calleesCheck`), at every runtime interface: no premise about a runtime
interface is left. -/

/-- The certificate of the module route, plain data with no proof: the index of each function
of the module in the evaluation of the input, with the witness of the body validator for its
body (`Calls.calleesCheck`), the fuel `depth` of the readback of the input's declaration
(`Calls.ModuleReadback`), and the names `links` of the header-row externs that the bodies call
(`Calls.moduleLinks`; none by default), whose call targets come first in the call table
(`moduleTargets`). -/
structure ModuleCertificate where
  /-- The index of each function of the module in the evaluation, with the witness of its body.
  -/
  entries : List (Nat × BodyWitness)
  /-- The fuel of the readback denotation of the input's declaration. -/
  depth : Nat
  /-- The names of the header-row externs that the bodies of the module call (`lean.h`
  functions of `UIntHeaderClight.definitions`). -/
  links : List Name := []

/-- The call target of the member `member` in the program of `input` at the function map
`functions` (of a module), when `functions` maps its declaration to its function and the lowered
definitions of `input` define its identifier as that function (both decided); its program facts
are `Closing.Input.lowered_function_mem` and `Program.Certificate.definitionNamesNodup`. `none`
otherwise. -/
noncomputable def moduleTarget (input : Closing.Input) (functions : Name → Option Clight.Function)
    (member : Closing.Input) : Option (CallTarget input.program functions) :=
  if functionLookup : functions member.declaration.name = some member.function then
    if lookup : input.evaluation.lowered.definitions.lookup member.identifier =
        some (.function (.internal member.function)) then
      some ⟨member.declaration.name, member.identifier, member.function, functionLookup,
        input.lowered_function_mem lookup member.function_ordinary,
        Program.Certificate.definitionNamesNodup input.programCertificate⟩
    else none
  else none

/-- The call target of the header-row extern `name` (`Header.rowBodyOf?`: a `lean.h` function of
`UIntHeaderClight.definitions`) in the program of `input` at the function map `functions`: the
identifier `LP64ClightContext.sourceIdentifier` of the C symbol of its row and the function of its
table body over that naming, when `functions` maps `name` to that function and the lowered
definitions of `input` define the identifier as it, a function that initializes no module (all
decided; its program facts are `Closing.Input.lowered_function_mem` and
`Program.Certificate.definitionNamesNodup`). `none` otherwise. -/
noncomputable def linkTarget (input : Closing.Input) (functions : Name → Option Clight.Function)
    (name : Name) : Option (CallTarget input.program functions) :=
  match Header.rowBodyOf? name with
  | none => none
  | some body =>
    if functionLookup : functions name = some (body.function LP64ClightContext.sourceIdentifier)
    then
      if found : input.evaluation.lowered.definitions.lookup
          (LP64ClightContext.sourceIdentifier body.row.symbol) =
          some (.function (.internal (body.function LP64ClightContext.sourceIdentifier))) ∧
            Program.isModuleInitializer (body.function LP64ClightContext.sourceIdentifier) = false
      then
        some ⟨name, LP64ClightContext.sourceIdentifier body.row.symbol,
          body.function LP64ClightContext.sourceIdentifier, functionLookup,
          input.lowered_function_mem found.1 found.2,
          Program.Certificate.definitionNamesNodup input.programCertificate⟩
      else none
    else none

/-- The call table of the module of `members` linked with the header-row externs `links` in the
program of `input`, at the function map `Closing.moduleLinkedFunctions members
(Calls.moduleLinks links)`: the call target of each link that has one (`linkTarget`), in the order
of `links`, then that of each member that has one (`moduleTarget`), in the order of the members.
With no link, the call table of the members. -/
noncomputable def moduleTargets (input : Closing.Input) (members : List Closing.Input)
    (links : List Name) :
    List (CallTarget input.program
      (Closing.moduleLinkedFunctions members (Calls.moduleLinks links))) :=
  links.filterMap
      (linkTarget input (Closing.moduleLinkedFunctions members (Calls.moduleLinks links))) ++
    members.filterMap
      (moduleTarget input (Closing.moduleLinkedFunctions members (Calls.moduleLinks links)))

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- **The check of the module route at a pipeline input.** With the members
`input.membersAt (certificate.entries.map Prod.fst)` of the evaluation of `input`: the index of
`input` is among the entries, its body is code (`Closing.Input.isCode`), the closure check
`Calls.closedCheck` and the entry check `Closing.Input.entryCheck` hold at it, the bodies of the
module have lexically scoped join points (`Source.Claim.bodiesScopedCheck`), no member is named
by a modeled extern (`Source.primNames`), the readback of the input's declaration at the fuel
`certificate.depth` answers the call on `arguments` with `result` (`Calls.readbackCheck`), and
`Calls.calleesCheck` holds at the entries and the call table `moduleTargets` of the links
`certificate.links` and the members. A computation on the certificate; the names are compared by the
UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
noncomputable def moduleCheck (input : Closing.Input)
    (arguments : List CertiLean.Runtime.Scalar) (result : CertiLean.Runtime.Scalar)
    (certificate : ModuleCertificate) : Bool :=
  decide (input.index ∈ certificate.entries.map Prod.fst) &&
    input.isCode &&
    Calls.closedCheck input &&
    input.entryCheck &&
    Source.Claim.bodiesScopedCheck
      (Calls.moduleDecls (input.membersAt (certificate.entries.map Prod.fst))) &&
    decide (∀ member ∈ input.membersAt (certificate.entries.map Prod.fst),
      member.declaration.name ∉ Source.primNames) &&
    Calls.readbackCheck (input.membersAt (certificate.entries.map Prod.fst)) input
      certificate.depth arguments result &&
    Calls.calleesCheck input certificate.entries
      (moduleTargets input (input.membersAt (certificate.entries.map Prod.fst))
        certificate.links)

end ByteComparisons

/-- **Soundness of the module check (every certificate).** If `moduleCheck` holds and `arguments`
have the parameter types of `input`, the call of the input's function on the Clight values of
`arguments` returns the Clight value of `result` from every memory and continuation of every
runtime interface (`Returns`): `Calls.returns_of_calleesCheck` at the links
`Calls.moduleLinks certificate.links` (extern links, `Calls.moduleLinks_linked`), whose premise
that every member is a `ReadyCallee` at every runtime interface is `Calls.calleesCheck`. -/
theorem returns_of_moduleCheck {input : Closing.Input}
    {arguments : List CertiLean.Runtime.Scalar} {result : CertiLean.Runtime.Scalar}
    {certificate : ModuleCertificate}
    (checked : moduleCheck input arguments result certificate = true)
    (typed :
      arguments.map CertiLean.Runtime.Scalar.impureType = input.parameters.map (·.type)) :
    Returns input.program input.function arguments result := by
  simp only [moduleCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨mem, isCode⟩, closed⟩, entryChecked⟩, joins⟩, notExtern⟩, readback⟩, callees⟩ :=
    checked
  exact Calls.returns_of_calleesCheck (Calls.moduleLinks_linked _) callees
    (by simpa only [decide_eq_true_eq] using notExtern)
    (of_decide_eq_true mem) isCode closed joins entryChecked typed
    (Calls.of_readbackCheck readback)

/-- The route of the body of a certified function: a closed fragment (`inputCheckAt`), or the
module route with its module certificate (`moduleCheck`). -/
inductive Route where
  /-- A body of a closed fragment, which makes no call. -/
  | fragment (fragment : Fragment)
  /-- A body that calls the functions of its module. -/
  | module (certificate : ModuleCertificate)

/-- **The check of the entry run at a pipeline input and a route.** At a fragment, `inputCheckAt`;
at the module route, `moduleCheck` with the parameter-type, member, entry-name and word checks of
`inputCheckAt`. It decides no equality of a program input, an identifier or a Clight function
given from outside. -/
noncomputable def routeCheckAt (entry : Clight.Ident)
    (arguments : List CertiLean.Runtime.Scalar) (result : CertiLean.Runtime.Scalar)
    (word : UInt32) (input : Closing.Input) : Route → Bool
  | .fragment fragment => inputCheckAt entry arguments result word ⟨input, fragment⟩
  | .module certificate =>
      moduleCheck input arguments result certificate &&
        typedCheck arguments input.parameters &&
        memberCheck input &&
        decide (entry ∉ input.program.input.definitions.map Prod.fst) &&
        decide (input.function.parameters.map Prod.snd = arguments.map scalarCType) &&
        wordCheck input.function result word

/-- **What `routeCheckAt` gives (every route).** The call of the input's function on the Clight
values of `arguments` returns the Clight value of `result` (`Returns`: `of_inputCheckAt` at a
fragment, `returns_of_moduleCheck` at the module route), and the member, entry-name,
parameter-type and word premises of `runs_of_returns` hold. -/
theorem of_routeCheckAt {entry : Clight.Ident} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {input : Closing.Input}
    {route : Route} (checked : routeCheckAt entry arguments result word input route = true) :
    Returns input.program input.function arguments result ∧ memberCheck input = true ∧
      entry ∉ input.program.input.definitions.map Prod.fst ∧
      input.function.parameters.map Prod.snd = arguments.map scalarCType ∧
      wordCheck input.function result word = true := by
  cases route with
  | fragment fragment => exact of_inputCheckAt (certificate := ⟨input, fragment⟩) checked
  | module certificate =>
    simp only [routeCheckAt, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨⟨moduleChecked, typed⟩, member⟩, fresh⟩, parameterTypes⟩, wordChecked⟩ := checked
    exact ⟨returns_of_moduleCheck moduleChecked (of_typedCheck typed), member,
      of_decide_eq_true fresh, of_decide_eq_true parameterTypes, wordChecked⟩

end CertiLean.EndToEnd.EntryCheck

/-! ## The global-name checks by identifiers

`Evaluation.globalsCheck` and `Evaluation.definedGlobalsTest` compare the global names of the
lowered unit by their numbers `Clight.Positive.toNat`, which have eight bits for each byte of a
source name. `Evaluation.globalsCheckWithoutNumbers` and
`Evaluation.definedGlobalsTestWithoutNumbers` decide the same facts on the identifiers
themselves (`Clight.Positive`, binary), with no number computed from a name; they are equal to the
tests by numbers at every evaluation (`globalsCheckWithoutNumbers_eq`,
`definedGlobalsTestWithoutNumbers_eq`) because `Clight.Positive.toNat` is injective. `inputOf`
decides them. -/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- At an injective numbering `f`, whether the number of `value` is among the numbers of `others`
is the decision of `value ∈ others`. -/
theorem any_beq_map_eq_decide {α : Type _} [DecidableEq α] {f : α → Nat}
    (injective : Function.Injective f) (value : α) (others : List α) :
    (others.map f).any (Nat.beq (f value)) = decide (value ∈ others) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, Nat.beq_eq, injective.eq_iff,
    decide_eq_true_eq]
  exact ⟨fun ⟨_, mem, same⟩ => same ▸ mem, fun mem => ⟨value, mem, rfl⟩⟩

/-- **`natDisjointCheck` at an injective numbering (every list).** For an injective `f`,
`natDisjointCheck` of the numbers that `f` gives the members of `values` and `others` decides,
member by member, that no member of `values` is a member of `others`. -/
theorem natDisjointCheck_map_eq_decide {α : Type _} [DecidableEq α] {f : α → Nat}
    (injective : Function.Injective f) (values others : List α) :
    natDisjointCheck (values.map f) (others.map f) =
      values.all fun value => !decide (value ∈ others) := by
  simp only [natDisjointCheck, List.all_map, Function.comp_def, any_beq_map_eq_decide injective]

namespace Evaluation

/-- `globalsCheck` on the identifiers: the fields `own`, `disjoint` and `resolved` of
`Evaluation.Checks` for the evaluation `e` under `cfg` with the facts `facts`, the names compared
as `Clight.Positive` identifiers (no number computed from a name), and the names of the prelude of
`facts` in place of their numbers. -/
def globalsCheckWithoutNumbers {cfg : Config} (facts : cfg.Facts) (e : Evaluation) : Bool :=
  decide ((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).Nodup &&
    ((e.lowered.stringGlobals ++ e.lowered.definitions.filter fun entry =>
        !(decide (entry.1 ∈ (facts.helpers ++ facts.header.definitions).map Prod.fst) &&
          Program.repeatsDeclaration facts.header.definitions entry)).map Prod.fst).all
      (fun name => !decide (name ∈ (facts.helpers ++ facts.header.definitions).map Prod.fst)) &&
    decide (Program.unresolvedHeaderCallees cfg.context e.lowered.definitions
      (facts.helpers ++ e.lowered.stringGlobals ++ facts.header.definitions ++
        e.lowered.definitions) = [])

/-- **`globalsCheckWithoutNumbers` is `globalsCheck` (every evaluation).** At the numbers
`reserved` of the prelude's names, the test on the identifiers is the test by numbers. -/
theorem globalsCheckWithoutNumbers_eq {cfg : Config} {facts : cfg.Facts} {reserved : List Nat}
    (reserved_eq :
      ((facts.helpers ++ facts.header.definitions).map Prod.fst).map Clight.Positive.toNat =
        reserved)
    (e : Evaluation) : globalsCheckWithoutNumbers facts e = globalsCheck facts reserved e := by
  subst reserved_eq
  simp only [globalsCheckWithoutNumbers, globalsCheck, globalNamesCheck,
    ↓all_not_hasNumber_ofNumbers,
    hasNumber_ofNumbers_eq_any, nodupCheck_eq_natNodupCheck, Clight.Positive.number_eq_toNat,
    NameIndex.natNodupCheck_map_eq_decide Clight.Positive.toNat_injective,
    natDisjointCheck_map_eq_decide Clight.Positive.toNat_injective,
    any_beq_map_eq_decide Clight.Positive.toNat_injective]

/-- `definedGlobalsTest` on the identifiers: the fields `own`, `disjoint` and `resolved` of
`Evaluation.DefinedChecks` and the check `definesOnly`, the names compared as `Clight.Positive`
identifiers (no number computed from a name). -/
def definedGlobalsTestWithoutNumbers (context : ToClight.Context)
    (helpers : List (Clight.Ident × Clight.GlobDef)) (header : Program.HeaderBoundary)
    (e : Evaluation) : Bool :=
  decide ((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).Nodup &&
    ((e.lowered.stringGlobals ++
        Program.withoutRepeatedDeclarations
          (header.withoutDefined e.lowered.definitions).definitions
          e.lowered.definitions).map Prod.fst).all
      (fun name => !decide (name ∈
        (helpers ++ (header.withoutDefined e.lowered.definitions).definitions).map Prod.fst)) &&
    decide (Program.unresolvedHeaderCallees context e.lowered.definitions
      (helpers ++ e.lowered.stringGlobals ++
        (header.withoutDefined e.lowered.definitions).definitions ++ e.lowered.definitions) =
          []) &&
    header.definesOnly LP64ClightContext.context e.lowered.definitions Closing.definableHeaderNames

/-- **`definedGlobalsTestWithoutNumbers` is `definedGlobalsTest` (every evaluation).** -/
theorem definedGlobalsTestWithoutNumbers_eq (context : ToClight.Context)
    (helpers : List (Clight.Ident × Clight.GlobDef)) (header : Program.HeaderBoundary)
    (e : Evaluation) :
    definedGlobalsTestWithoutNumbers context helpers header e =
      definedGlobalsTest context helpers header e := by
  simp only [definedGlobalsTestWithoutNumbers, definedGlobalsTest, ↓all_not_hasNumber_ofNumbers,
    nodupCheck_eq_natNodupCheck, Clight.Positive.number_eq_toNat,
    NameIndex.natNodupCheck_map_eq_decide Clight.Positive.toNat_injective,
    natDisjointCheck_map_eq_decide Clight.Positive.toNat_injective]

end Evaluation

end CertiLean.EndToEnd

namespace CertiLean.EndToEnd.EntryCheck

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight

attribute [local instance high] Clight.decEqCType

/-! ## The certificate as data

The certificate of `check` is plain data: the recording of the module, the flags `inlineClosure`
and `filtered`, the position `index` of the function and the fragment of its body. `check`
evaluates the pipeline on the recording (`evaluate`), rechecks `Evaluation.Valid`
(`evaluate_valid`) and the checks that `evaluate` does not compute (`Evaluation.globalsCheck`, or
`Evaluation.definedGlobalsTest` when `filtered`, both decided on the identifiers), with the
rendering equation `render_eq` from `Render.render_eq_of_valid` rather than a check of the row's
text, and builds the pipeline input (`inputOf`) on which it runs
`inputCheck`. -/

/-- The numbers of the names that the CompCert helpers and the header of
`Config.lp64WithFacts inlineClosure` define, read from those facts: no number is computed when
the definition is unfolded, so `reservedNumbers_eq` holds by `rfl` and a checker that re-checks
the closure of `check` decides no number for it. They are the literals `lp64ReservedNumbers` (for
`false`, `lp64Facts_reservedNumbers`) and `lp64InlineClosureReservedNumbers` (for `true`,
`lp64InlineClosureFacts_reservedNumbers`), which the kernel-checked certificates of
`CertiLean.Tactic.Certify.Verdict` pass to `Evaluation.checks_of_globalsCheck_of_eq`. -/
noncomputable def reservedNumbers (inlineClosure : Bool) : List Nat :=
  (((Config.lp64WithFacts inlineClosure).helpers ++
      (Config.lp64WithFacts inlineClosure).header.definitions).map Prod.fst).map
    Clight.Positive.toNat

/-- `reservedNumbers inlineClosure` are the numbers of the names of the prelude of
`Config.lp64WithFacts inlineClosure`, by definition (`rfl`). -/
theorem reservedNumbers_eq : ∀ inlineClosure : Bool,
    (((Config.lp64WithFacts inlineClosure).helpers ++
        (Config.lp64WithFacts inlineClosure).header.definitions).map Prod.fst).map
      Clight.Positive.toNat = reservedNumbers inlineClosure :=
  fun _ => rfl

/-- The pipeline input of the function at `index` of the evaluation of `recording` under
`Config.lp64With inlineClosure`, when the evaluation succeeds and its checks pass: the input
`Closing.Input.ofChecks` from `Evaluation.globalsCheck` when not `filtered`, and the input
`Closing.Input.ofDefinedChecks` from `Evaluation.definedGlobalsTest` when `filtered` (which
`Closing.Input` allows only without `inlineClosure`), both tests decided on the identifiers
(`Evaluation.globalsCheckWithoutNumbers_eq`, `Evaluation.definedGlobalsTestWithoutNumbers_eq`).
In both, `render_eq` is `Render.render_eq_of_valid` and `index` is below the number of
definitions. `none` otherwise. -/
noncomputable def inputOf (recording : Recording) (index : Nat) :
    (inlineClosure filtered : Bool) → Option Closing.Input
  | inlineClosure, false =>
      match evaluated : evaluate (Config.lp64With inlineClosure) recording with
      | .error _ => none
      | .ok evaluation =>
          if checked : (Evaluation.globalsCheckWithoutNumbers (Config.lp64WithFacts inlineClosure)
                evaluation &&
              decide (index < evaluation.definitions.length)) = true then
            some (Closing.Input.ofChecks recording evaluation inlineClosure
              (evaluate_valid evaluated)
              (Evaluation.checks_of_globalsCheck (reservedNumbers_eq inlineClosure)
                (Render.render_eq_of_valid (evaluate_valid evaluated))
                ((Evaluation.globalsCheckWithoutNumbers_eq (reservedNumbers_eq inlineClosure)
                  evaluation).symm.trans
                  (Bool.and_eq_true_iff.mp checked).1))
              index (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2))
          else none
  | false, true =>
      match evaluated : evaluate (Config.lp64With false) recording with
      | .error _ => none
      | .ok evaluation =>
          if checked : (Evaluation.definedGlobalsTestWithoutNumbers (Config.lp64With false).context
                (Config.lp64WithFacts false).helpers (Config.lp64WithFacts false).header
                evaluation &&
              decide (index < evaluation.definitions.length)) = true then
            some (Closing.Input.ofDefinedChecks recording evaluation (evaluate_valid evaluated)
              (Evaluation.definedChecks_of_definedGlobalsTest (facts := Config.lp64WithFacts false)
                (Render.render_eq_of_valid (evaluate_valid evaluated))
                ((Evaluation.definedGlobalsTestWithoutNumbers_eq _ _ _ _).symm.trans
                  (Bool.and_eq_true_iff.mp checked).1)).1
              (Evaluation.definedChecks_of_definedGlobalsTest (facts := Config.lp64WithFacts false)
                (Render.render_eq_of_valid (evaluate_valid evaluated))
                ((Evaluation.definedGlobalsTestWithoutNumbers_eq _ _ _ _).symm.trans
                  (Bool.and_eq_true_iff.mp checked).1)).2
              index (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2))
          else none
  | true, true => none

/-- The selection of a function in a recorded module: the recording, the closure flag of
`Config.lp64With`, whether the input is `filtered`, and the position `index` of the function in
the evaluation's definitions. The certificates of `EntryCheck.check` and `Calls.check` extend
it. -/
structure Selection where
  /-- The recording of the module. -/
  recording : Recording
  /-- The configuration flag of `Config.lp64With`. -/
  inlineClosure : Bool
  /-- Whether the input is checked against the filtered header (`Evaluation.DefinedChecks`). -/
  filtered : Bool
  /-- The position of the function in the evaluation's definitions. -/
  index : Nat

/-- The pipeline input of a selection (`inputOf`), when its checks pass. -/
noncomputable def Selection.input? (selection : Selection) : Option Closing.Input :=
  inputOf selection.recording selection.index selection.inlineClosure selection.filtered

/-- The certificate of the check, plain data with no proof: the recording of the module, whether
the closure is inlined (`Config.lp64With inlineClosure`), whether the input is `filtered`, the
position `index` of the function in the evaluation's definitions, and the route of its body (a
closed fragment, or the module route with its module certificate).
-/
structure Certificate extends Selection where
  /-- The route of its body: a closed fragment, or the module route (`Route.module`). -/
  route : Route

/-- The program input, the identifier and the Clight function of the pipeline input of a
certificate (`Selection.input?`): the program at which `checkAt_sound` states the entry run. -/
noncomputable def Certificate.target? (certificate : Certificate) :
    Option (Clight.ProgramInput × Clight.Ident × Clight.Function) :=
  certificate.input?.map fun input => (input.program.input, input.identifier, input.function)

/-- **The check of the entry run at the certificate's program.** The pipeline evaluates on the
recording of the certificate and its checks pass (`Selection.input?`), and `routeCheckAt` holds
at that input and the route of the certificate. It decides no equality of a program input, an
identifier or a function given from outside; `checkAt_sound` takes the target of the certificate
as a premise (`Certificate.target?`), which a consumer proves by conversion. -/
noncomputable def checkAt (entry : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : Certificate) : Bool :=
  match certificate.input? with
  | some closingInput => routeCheckAt entry arguments result word closingInput certificate.route
  | none => false

/-- **The check of the entry run.** The pipeline evaluates on the recording of the certificate
and its checks pass (`Selection.input?`, with `Evaluation.Valid` rechecked by `evaluate_valid`),
`routeCheckAt` holds at that input and the route of the certificate, and `input`, `callee` and
`function` are the program input, the identifier and the function of that input. At a fragment
route this is `inputCheck` at that input and the fragment. -/
noncomputable def check (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : Certificate) : Bool :=
  match certificate.input? with
  | some closingInput =>
      routeCheckAt entry arguments result word closingInput certificate.route &&
        decide (input = closingInput.program.input) &&
        decide (callee = closingInput.identifier) &&
        decide (function = closingInput.function)
  | none => false

/-- `check` is `checkAt` and the decision that `input`, `callee` and `function` are the target of
the certificate, at every input and every certificate. -/
theorem check_eq (input : Clight.ProgramInput) (callee entry : Clight.Ident)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar)
    (result : CertiLean.Runtime.Scalar) (word : UInt32) (certificate : Certificate) :
    check input callee entry function arguments result word certificate =
      (checkAt entry arguments result word certificate &&
        decide (certificate.target? = some (input, callee, function))) := by
  unfold check checkAt Certificate.target?
  cases certificate.input? with
  | none => rfl
  | some closingInput =>
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_some, Option.some.injEq,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨⟨checked, inputEq⟩, calleeEq⟩, functionEq⟩ =>
          ⟨checked, inputEq.symm, calleeEq.symm, functionEq.symm⟩,
        fun ⟨checked, inputEq, calleeEq, functionEq⟩ =>
          ⟨⟨⟨checked, inputEq.symm⟩, calleeEq.symm⟩, functionEq.symm⟩⟩

/-- **Soundness of the check at the certificate's program (every certificate).** If `checkAt`
holds and the target of the certificate is `input`, `callee` and `function`, then every checked
program whose input is `input` with the entry `callEntry callee temp function arguments`
appended as `main` (`zeroParameterProgram`) runs at every runtime interface from every initial
state by the Clight steps of `clightModel` at `Clight1FunctionEntry` to a final state with result
`word` (`RunsToFinal`). -/
theorem checkAt_sound {entry temp : Clight.Ident} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    {input : Clight.ProgramInput} {callee : Clight.Ident} {function : Clight.Function}
    (checked : checkAt entry arguments result word certificate = true)
    (target : certificate.target? = some (input, callee, function)) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  unfold checkAt at checked
  unfold Certificate.target? at target
  split at checked
  next closingInput computed =>
    rw [computed, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at target
    obtain ⟨rfl, rfl, rfl⟩ := target
    obtain ⟨returns, member, fresh, parameterTypes, wordChecked⟩ := of_routeCheckAt checked
    exact runs_of_returns returns member fresh parameterTypes wordChecked
  next => cases checked

/-- **Soundness of the check (every certificate).** If `check` holds, then every checked program
whose input is `input` with the entry `callEntry callee temp function arguments` appended as
`main` (`zeroParameterProgram`) runs at every runtime interface from every initial state by the
Clight steps of `clightModel` at `Clight1FunctionEntry` to a final state with result `word`
(`RunsToFinal` at the entry with these fields). No premise but the check, whose certificate is
data: a corollary of
`checkAt_sound` by `check_eq`. -/
theorem check_sound {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    (checked : check input callee entry function arguments result word certificate = true) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram input entry (callEntry callee temp function arguments) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state word := by
  rw [check_eq, Bool.and_eq_true] at checked
  exact checkAt_sound checked.1 (of_decide_eq_true checked.2)

/-- **What `check` gives at a certificate whose pipeline input is `closingInput` (every
certificate).** The call of the function of `closingInput` on the Clight values of `arguments`
returns the Clight value of `result` (`Returns`, at either route: `of_routeCheckAt`), the member,
entry-name, parameter-type and word premises of `runs_of_returns` hold at `closingInput`, and
`input`, `callee` and `function` are its program input, identifier and function. -/
theorem of_check {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    {closingInput : Closing.Input} (computed : certificate.input? = some closingInput)
    (checked : check input callee entry function arguments result word certificate = true) :
    Returns closingInput.program closingInput.function arguments result ∧
      memberCheck closingInput = true ∧
      entry ∉ closingInput.program.input.definitions.map Prod.fst ∧
      closingInput.function.parameters.map Prod.snd = arguments.map scalarCType ∧
      wordCheck closingInput.function result word = true ∧
      input = closingInput.program.input ∧ callee = closingInput.identifier ∧
      function = closingInput.function := by
  unfold check at checked
  rw [computed] at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨routed, inputEq⟩, calleeEq⟩, functionEq⟩ := checked
  obtain ⟨returns, member, fresh, parameterTypes, wordChecked⟩ := of_routeCheckAt routed
  exact ⟨returns, member, fresh, parameterTypes, wordChecked, of_decide_eq_true inputEq,
    of_decide_eq_true calleeEq, of_decide_eq_true functionEq⟩

end CertiLean.EndToEnd.EntryCheck
