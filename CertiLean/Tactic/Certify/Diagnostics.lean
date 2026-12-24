/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Certify.Total

/-!
# Texts and diagnostics of the selection phase

The texts that the rejections of `certifyDeclaration` (`Tactic.Certify.Declaration`)
print for LCNF nodes and Clight identifiers (`codeText`, `identifierText`), and
the diagnostics of the selection phase S: why the impure code of a declaration
is not a `return`, a straight line or a cases line (`returnRejection`,
`straightLineRejection`, `casesLineRejection`, `lineRejection`), why its tags
or parameters fall outside the fragments (`tagRejection`, `parameterRejection`,
`calleeParameterRejection`), and which parts of a readiness check evaluate to
`false` (`falseReadinessParts`). It also holds the reason of G for holes that
call a comparison of the contract registry or an `ofNat` or `ofInt` extern
(`Contract.holeReason?`). Every
function here only computes text; none decides a verdict.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic


/-- The name of a fragment, as diagnostics print it. -/
def _root_.CertiLean.EndToEnd.Fragment.text : Fragment → String
  | .return => "return"
  | .straightLine => "straightLine"
  | .casesLine => "casesLine"

/-! ## Texts of LCNF nodes -/

/-- The text of the variable `fvarId`: its binder name in `names`, or its unique name. -/
def variableText (names : List (FVarId × Name)) (fvarId : FVarId) : String :=
  toString ((names.lookup fvarId).getD fvarId.name)

/-- The text of an argument. -/
def argumentText (names : List (FVarId × Name)) : Arg .impure → String
  | .fvar fvarId => variableText names fvarId
  | _ => "◾"

/-- The text of a literal. -/
def literalText : LitValue → String
  | .nat value => toString value
  | .str value => value.quote
  | .uint8 value => toString value
  | .uint16 value => toString value
  | .uint32 value => toString value
  | .uint64 value => toString value
  | .usize value => toString value

/-- The text of the application of `head` to `arguments`. -/
def applicationText (names : List (FVarId × Name)) (head : String)
    (arguments : Array (Arg .impure)) : String :=
  " ".intercalate (head :: arguments.toList.map (argumentText names))

/-- The text of the value of a `let`. -/
def letValueText (names : List (FVarId × Name)) : LetValue .impure → String
  | .lit literal => literalText literal
  | .erased => "◾"
  | .fvar fvarId arguments => applicationText names (variableText names fvarId) arguments
  | .ctor info arguments => applicationText names (toString info.name) arguments
  | .fap function arguments => applicationText names (toString function) arguments
  | .pap function arguments => applicationText names s!"pap {function}" arguments
  | .oproj index var => s!"proj[{index}] {variableText names var}"
  | .uproj index var => s!"uproj[{index}] {variableText names var}"
  | .sproj count offset var => s!"sproj[{count}, {offset}] {variableText names var}"
  | .reset count var => s!"reset[{count}] {variableText names var}"
  | .reuse var info _ arguments =>
      applicationText names s!"reuse {variableText names var} in {info.name}" arguments
  | .box _ var => s!"box {variableText names var}"
  | .unbox var => s!"unbox {variableText names var}"
  | .isShared var => s!"isShared {variableText names var}"
  | .proj .. | .const .. => "a pure value"

/-- The text of the head node of a body. -/
def codeText (names : List (FVarId × Name)) : Code .impure → String
  | .let declaration _ =>
      s!"let {declaration.binderName} := {letValueText names declaration.value}"
  | .jp declaration _ => s!"join point {declaration.binderName}"
  | .jmp fvarId _ => s!"jump to {variableText names fvarId}"
  | .cases cases => s!"cases on {variableText names cases.discr} : {cases.typeName}"
  | .return fvarId => s!"return {variableText names fvarId}"
  | .unreach _ => "unreachable"
  | .oset fvarId .. => s!"oset {variableText names fvarId}"
  | .uset fvarId .. => s!"uset {variableText names fvarId}"
  | .sset fvarId .. => s!"sset {variableText names fvarId}"
  | .setTag fvarId .. => s!"setTag {variableText names fvarId}"
  | .inc fvarId .. => s!"inc {variableText names fvarId}"
  | .dec fvarId .. => s!"dec {variableText names fvarId}"
  | .del fvarId .. => s!"del {variableText names fvarId}"
  | .fun declaration .. => s!"local function {declaration.binderName}"

/-! ## Diagnostics of the selection phase -/

/-- Why the `return` fragment rejects a body, or `none`. -/
def returnRejection (names : List (FVarId × Name)) : Code .impure → Option String
  | .return _ => none
  | code => some s!"the body starts with {codeText names code}, not a return"

/-- Why the straight-line fragment rejects a body, at the first node it rejects, or `none`. -/
def straightLineRejection (names : List (FVarId × Name)) : Code .impure → Option String
  | .return _ => none
  | .let declaration next =>
      if CompCert.V318.Concrete.Runtime.StraightLineReady.letValueReady declaration then
        straightLineRejection ((declaration.fvarId, declaration.binderName) :: names) next
      else
        some s!"let {declaration.binderName} := {letValueText names declaration.value} is \
          not an erased value, a small natural literal or a scalar literal"
  | code => some s!"{codeText names code} is not a let or a return"

/--
Why the casesLine fragment rejects a body in the emitter context `directContext`,
at the first node it rejects, or `none`.
-/
partial def casesLineRejection (directContext : EmitC.Direct.Context)
    (names : List (FVarId × Name)) : Code .impure → Option String
  | .return _ => none
  | .let declaration next =>
      if CompCert.V318.Concrete.Runtime.StraightLineReady.letValueReady declaration then
        casesLineRejection directContext ((declaration.fvarId, declaration.binderName) :: names)
          next
      else
        some s!"let {declaration.binderName} := {letValueText names declaration.value} is \
          not an erased value, a small natural literal or a scalar literal"
  | .cases cases =>
      let type? := directContext.localType cases.discr
      if !CompCert.V318.Concrete.Runtime.CasesLineReady.isUInt8 type? then
        let typeText := match type? with
          | some type => s!"the type {type}"
          | none => "no type"
        some s!"cases on {variableText names cases.discr} : {cases.typeName}: the \
          discriminant has {typeText} in the emitter context, not UInt8"
      else
        cases.alts.toList.findSome? fun alternative =>
          casesLineRejection directContext names alternative.getCode
  | code => some s!"{codeText names code} is not a let, a cases block on a byte or a return"

/-- The bits of `identifier` below its leading one, the most significant first. -/
def identifierBits (identifier : CompCert.V318.Clight.Positive) (bits : List Bool := []) :
    List Bool :=
  match identifier with
  | .one => bits
  | .bit0 identifier => identifierBits identifier (false :: bits)
  | .bit1 identifier => identifierBits identifier (true :: bits)

/--
The character codes of the groups of 21 bits of `bits`, each group with the lowest bit of its
code first, as `EmitC.LP64ClightContext.appendIdentifierCharacter` appends them.
-/
partial def identifierCodes : List Bool → List Nat
  | [] => []
  | bits =>
      (bits.take 21).foldr (fun bit code => 2 * code + if bit then 1 else 0) 0 ::
        identifierCodes (bits.drop 21)

/--
The name `name` with `EmitC.LP64ClightContext.sourceIdentifier name = identifier` when
`identifier` has that form, and the number of `identifier` otherwise.
-/
def identifierText (identifier : CompCert.V318.Clight.Positive) : String :=
  let bits := identifierBits identifier
  if bits.getLast? == some false && (bits.length - 1) % 21 == 0 then
    String.ofList ((identifierCodes bits.dropLast).map Char.ofNat)
  else
    toString (CompCert.V318.Clight.Positive.toNat identifier)

/-- Which tag condition of `CasesReady` a `cases` block fails in `globals`. -/
def tagRejection (globals : GlobalInfo) (cases : Cases .impure) : String :=
  let tags := caseTags globals cases.alts
  if cases.alts.size = 0 then "it has no alternative"
  else if !decide ((explicitTags cases.alts).Pairwise (· ≠ ·)) then
    "two alternatives have the same tag"
  else if let some info := (explicitConstructors cases.alts).find? fun info =>
      globals.constructorTags info.name != tags || !tags.contains info.cidx then
    s!"the constructor {info.name} of an alternative is not of the type of the first one"
  else if defaultCount cases.alts > 1 then "it has more than one default alternative"
  else if let some tag := tags.find? fun tag => !(explicitTags cases.alts).contains tag then
    s!"without a default alternative, the tag {tag} has no alternative"
  else "the tag conditions fail"

/--
Why `lexicalCheck globals bound` rejects a body, at the first node it rejects,
or `none`.
-/
partial def lexicalRejection (globals : GlobalInfo) (names : List (FVarId × Name)) :
    List FVarId → Code .impure → Option String
  | bound, .return fvarId =>
      if bound.contains fvarId then none
      else some s!"return {variableText names fvarId} returns a variable bound by no let \
        or parameter"
  | bound, .let declaration next =>
      if bound.contains declaration.fvarId then
        some s!"let {declaration.binderName} binds a variable bound before"
      else if !literalTyped declaration then
        some s!"let {declaration.binderName} : {declaration.type} does not have the type \
          of its literal"
      else if !valueBound bound declaration.value then
        some s!"let {declaration.binderName} reads a variable bound by no let or parameter"
      else
        lexicalRejection globals ((declaration.fvarId, declaration.binderName) :: names)
          (declaration.fvarId :: bound) next
  | bound, .inc fvarId _ _ _ next _ =>
      if bound.contains fvarId then lexicalRejection globals names bound next
      else some s!"inc {variableText names fvarId} increments a variable bound by no let or \
        parameter"
  | bound, .cases cases =>
      let head := s!"cases on {variableText names cases.discr} : {cases.typeName}"
      if !bound.contains cases.discr then
        some s!"{head} inspects a variable bound by no let or parameter"
      else if !casesCheck globals cases then
        some s!"{head}: {tagRejection globals cases}"
      else
        cases.alts.toList.findSome? fun
          | .ctorAlt info code _ =>
              if !ctorCheck info then
                some s!"{head}: the constructor {info.name} is beyond the limits of \
                  RuntimeLimits.lean64"
              else lexicalRejection globals names bound code
          | .default code => lexicalRejection globals names bound code
          | .alt .. => some s!"{head} has a pure alternative"
  | _, code => some s!"{codeText names code} is not a let, a cases block or a return"

/-- Why `Closing.lineValueCheck globals bound` rejects the value of a `let`. -/
def lineValueRejection (globals : GlobalInfo) (bound : List FVarId) :
    LetValue .impure → String
  | .lit _ => "a literal that does not have the type of the let"
  | .ctor info arguments =>
      if !ctorCheck info then s!"the constructor {info.name} is beyond the limits of \
        RuntimeLimits.lean64"
      else if arguments.size != info.size then
        s!"the constructor {info.name} has {info.size} fields and {arguments.size} arguments"
      else "an argument is a variable bound by no let or parameter"
  | .fap name arguments =>
      if globals.functionArity name != some arguments.size then
        s!"a call of {name}, which the emitter context does not resolve to a function with \
          {arguments.size} parameters and a signature of supported types"
      else "an argument is a variable bound by no let or parameter"
  | .oproj _ objectId | .isShared objectId =>
      if bound.contains objectId then "the value is not of the line route"
      else "it reads a variable bound by no let or parameter"
  | .box _ valueId =>
      if bound.contains valueId then "a box of a value whose type is not a scalar type"
      else "it reads a variable bound by no let or parameter"
  | .unbox valueId =>
      if bound.contains valueId then "an unbox to a type that is not a scalar type"
      else "it reads a variable bound by no let or parameter"
  | .fvar closure arguments =>
      if !bound.contains closure then "it applies a variable bound by no let or parameter"
      else if arguments.size == 0 || EmitC.RuntimeHeaderClight.closureMaxArgs < arguments.size then
        s!"a closure application to {arguments.size} arguments, which the line route takes \
          only to between 1 and {EmitC.RuntimeHeaderClight.closureMaxArgs}"
      else "an argument is a variable bound by no let or parameter"
  | _ => "a scalar projection, a partial application, a reset or a reuse, which the line route \
      does not take"

/--
Why `Closing.lineCheck globals bound` (the line route of the validator) rejects a body, at the
first node it rejects, or `none`.
-/
partial def lineRejection (globals : GlobalInfo) (names : List (FVarId × Name)) :
    List FVarId → Code .impure → Option String
  | bound, .return fvarId =>
      if bound.contains fvarId then none
      else some s!"return {variableText names fvarId} returns a variable bound by no let \
        or parameter"
  | _, .unreach _ => none
  | bound, .let declaration next =>
      if bound.contains declaration.fvarId then
        some s!"let {declaration.binderName} binds a variable bound before"
      else if !Closing.lineValueCheck globals bound declaration.type declaration.value then
        some s!"let {declaration.binderName} := {letValueText names declaration.value}: \
          {lineValueRejection globals bound declaration.value}"
      else
        lineRejection globals ((declaration.fvarId, declaration.binderName) :: names)
          (declaration.fvarId :: bound) next
  | bound, .cases cases =>
      let head := s!"cases on {variableText names cases.discr} : {cases.typeName}"
      if !bound.contains cases.discr then
        some s!"{head} inspects a variable bound by no let or parameter"
      else if !casesCheck globals cases then
        some s!"{head}: {tagRejection globals cases}"
      else
        cases.alts.toList.findSome? fun
          | .ctorAlt info code _ =>
              if !ctorCheck info then
                some s!"{head}: the constructor {info.name} is beyond the limits of \
                  RuntimeLimits.lean64"
              else lineRejection globals names bound code
          | .default code => lineRejection globals names bound code
          | .alt .. => some s!"{head} has a pure alternative"
  | bound, .inc fvarId _ _ _ next =>
      if bound.contains fvarId then lineRejection globals names bound next
      else some s!"inc {variableText names fvarId} reads a variable bound by no let or parameter"
  | bound, .dec fvarId count _ _ _ next =>
      if !bound.contains fvarId then
        some s!"dec {variableText names fvarId} reads a variable bound by no let or parameter"
      else if count != 1 then
        some s!"dec {variableText names fvarId} decrements by {count}, not 1"
      else lineRejection globals names bound next
  | bound, .sset fvarId _ _ valueId type next =>
      if !bound.contains fvarId || !bound.contains valueId then
        some s!"sset {variableText names fvarId} reads a variable bound by no let or parameter"
      else if !storedScalarType? type then
        some s!"sset {variableText names fvarId} stores a value of type {type}, which is not a \
          stored scalar type"
      else lineRejection globals names bound next
  | bound, .uset fvarId _ valueId next =>
      if !bound.contains fvarId || !bound.contains valueId then
        some s!"uset {variableText names fvarId} reads a variable bound by no let or parameter"
      else lineRejection globals names bound next
  | _, code => some s!"{codeText names code} is not a let, a cases block, an inc, a dec, a \
      scalar set, a return or unreachable"


/--
Why `Closing.selfCallsCheck current parameters` rejects a body, at the first node it rejects, or
`none`: a full application of `current` whose arguments are not ready for `parameters`, or a
local function declaration.
-/
partial def selfCallsRejection (current : Name) (parameters : List (Param .impure))
    (names : List (FVarId × Name)) : Code .impure → Option String
  | .let declaration next =>
      if !Closing.selfCallValueCheck current parameters declaration.value then
        some s!"let {declaration.binderName} := {letValueText names declaration.value}: a self \
          call whose arguments are not one per parameter, each a variable or an erased value at \
          a parameter of the erased or the void type"
      else
        selfCallsRejection current parameters
          ((declaration.fvarId, declaration.binderName) :: names) next
  | .cases cases =>
      cases.alts.toList.findSome? fun
        | .ctorAlt _ code _ | .default code => selfCallsRejection current parameters names code
        | .alt .. => some s!"cases on {variableText names cases.discr} : {cases.typeName} has a \
            pure alternative"
  | .jp declaration next =>
      match selfCallsRejection current parameters
          (declaration.params.toList.map (fun parameter => (parameter.fvarId, parameter.binderName))
            ++ names) declaration.value with
      | some reason => some reason
      | none =>
          selfCallsRejection current parameters
            ((declaration.fvarId, declaration.binderName) :: names) next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next | .uset _ _ _ next
  | .oset _ _ _ next | .setTag _ _ next | .del _ next =>
      selfCallsRejection current parameters names next
  | .return _ | .unreach _ | .jmp _ _ => none
  | code => some s!"{codeText names code} is a local function declaration"

/-- Why the parameters are not scalars of the `Runtime.Scalar` rows, or `none`. -/
def parameterRejection (parameters : List (Param .impure)) : Option String :=
  parameters.findSome? fun parameter =>
    match ScalarRow.ofImpureType? parameter.type with
    | some _ => none
    | none => some s!"parameter {parameter.binderName} : {parameter.type} is not of a \
        Runtime.Scalar row (UInt8, UInt16, UInt32, UInt64, USize, Float or Float32)"

/-- The body after its leading increments and `let`s of field projections, unboxes, partial
applications, constructors and boxes, the part of a body of the validator route that
`Closing.ProjectedLineReady.check` tests for the fragment `casesLine`. -/
def projectedLineRest : Code .impure → Code .impure
  | .let declaration next =>
      match declaration.value with
      | .oproj _ _ | .unbox _ | .pap _ _ | .ctor _ _ | .box _ _ => projectedLineRest next
      | _ => .let declaration next
  | .inc _ _ _ _ next _ => projectedLineRest next
  | code => code

/-- Why the parameters are not scalars of the `Runtime.Scalar` rows or objects
(`Direct.isObjectType`), the parameters of the validator route, or `none`. -/
def calleeParameterRejection (parameters : List (Param .impure)) : Option String :=
  parameters.findSome? fun parameter =>
    if (ScalarRow.ofImpureType? parameter.type).isSome ||
        EmitC.Direct.isObjectType parameter.type then none
    else some s!"parameter {parameter.binderName} : {parameter.type} is neither of a \
        Runtime.Scalar row (UInt8, UInt16, UInt32, UInt64, USize, Float or Float32) nor an object"

/--
The parts of `Closing.Input.check` the kernel evaluates past the selection
diagnostics, with what each one failing means.
-/
def readinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.entryCheck, "a parameter is not lowered to a C parameter of its scalar \
      row, or the emitted body does not lower to Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name")]

/--
The parts of `Closing.Input.objectCheck` the kernel evaluates past the selection
diagnostics, with what each one failing means.
-/
def objectReadinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.objectEntryCheck, "the parameter is not lowered to one C parameter of type \
      lean_object *, or the emitted body does not lower to Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name")]

/--
The parts of `Closing.Input.calleeCheck` the kernel evaluates past the selection
diagnostics, with what each one failing means.
-/
def calleeReadinessParts : List (Name × String) :=
  [(``Closing.Input.isCode, "the declaration has no body"),
   (``Closing.Input.functionCheck, "the declaration is not an active function of the emitter \
      context, or its C definition unpacks a parameter"),
   (``Closing.Input.calleeEntryCheck, "a parameter is not lowered to a C parameter of its \
      scalar row or to a lean_object * parameter, or the emitted body does not lower to \
      Clight"),
   (``Closing.Input.namesCheck, "the parameters and variables of the Clight function do not \
      have distinct names"),
   (``Closing.Input.localNamesCheck, "the local table gives two locals the same C name"),
   (``Closing.Input.externNameCheck, "the declaration is named by a modeled extern"),
   (``Closing.Input.papLocalCheck, "the target of a partial application has no C function, or \
      its C identifier names a parameter or variable of the Clight function"),
   (``Closing.Input.boxesCheck, "a box reads a local that is neither a parameter nor bound by \
      an earlier let")]

/-- The parts `parts` of the readiness check of `input` the kernel reduces to `false`. -/
def falseReadinessParts (parts : List (Name × String)) (input : Expr) : CoreM (List String) := do
  let env ← getEnv
  return parts.filterMap fun (part, meaning) =>
    match Kernel.whnf env {} (mkApp (mkConst part) input) with
    | .ok (.const ``Bool.false _) => some s!"{part.componentsRev.head!}: {meaning}"
    | _ => none

/-!
## The contract calls in certify's reasons

The comparisons `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and `Int.decLe`
of the contract registry (`CallResultType.contractNames`) are externs that
`CallResultType.checkExtern` accepts, whose inline `lean.h` functions `lean_nat_dec_eq`,
`lean_nat_dec_lt`, `lean_nat_dec_le`, `lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le`
call the runtime functions with contracts (`Simulation.Contract`). A lowered unit that declares these
functions defines them, with their compare bodies, `lean_is_scalar` and for the `Int` orders
`lean_scalar_to_int` (`ToClight.natCompareBodies`; `lean_nat_big_eq`, `lean_nat_big_lt`,
`lean_nat_big_le`, `lean_int_big_eq`, `lean_int_big_lt`, `lean_int_big_le` and the header's
`lean_unbox` stay external), and the call step of a `let` takes a call run under a world
predicate (`LetCall.run`, `LocatedRecursiveWith.callLetAt_of_lowering`). These comparisons have
call runs only under the memory-reading invariant `MpzTied` (`ClightCallRunAt`,
`NatComparison.callsRefineAt_prim`): the contract route of the validator (`Calls.contractNodes`,
`BodyProfile.contract`, `Closing.Input.CalleeEntryReady.contractCallRefines_linked`) takes them as
call targets in a body that passes `ContractLine.check`, on the callee and line routes.

`Contract.holeReason? holes` is the reason of certify for a body whose holes all call such a
comparison or an `ofNat` or `ofInt` extern (`Source.Model.ofNatNames`, `Source.Model.ofIntNames`,
also called only under `MpzTied`:
`Contract.OfNat.callsRefineAt_prim`) (`Tactic.Certify.uncheckedHoleRejection?`),
naming the callees, their `lean.h` functions and the missing step.
-/

namespace Contract

open CertiLean.CompCert.V318.Concrete.Runtime

/-- The callee of `hole` when `hole` is a `let` of a full application of a comparison of the
contract registry (`CallResultType.contractNames`), of an `ofNat` extern
(`Source.Model.ofNatNames`, whose `lean_uintN_of_nat` and `lean_intN_of_nat` call
`lean_unbox`), of an `ofInt` extern (`Source.Model.ofIntNames`, whose `lean_intN_of_int` calls
`lean_scalar_to_int64`), of an `ofBitVec` extern (`Source.Model.ofBitVecNames`, whose
`lean_uintN_of_nat_mk` calls `lean_uintN_of_nat` and `lean_dec`, `ToClight.ofBitVecBodies`) or of
another constant with the C function of one of them (`Source.canonical`). -/
def contractCallee? : Code .impure → Option Name
  | .let declaration _ => match declaration.value with
    | .fap name _ =>
      if Source.canonical name ∈
          CallResultType.contractNames ++ Source.Model.ofNatNames ++ Source.Model.ofIntNames ++
            Source.Model.ofBitVecNames then
        some name
      else none
    | _ => none
  | _ => none

/-- Whether a body has a `let` that `contractCallee?` names (a comparison of the contract registry,
an `ofNat`, `ofInt` or `ofBitVec` extern, or another constant with the C function of one of them),
in its spine (through count steps and scalar setters) or in an arm of one of its `cases` blocks. -/
partial def callsRegistry : Code .impure → Bool
  | code@(.let _ next) => (contractCallee? code).isSome || callsRegistry next
  | .cases cases => cases.alts.any fun alternative => callsRegistry alternative.getCode
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ =>
      callsRegistry next
  | _ => false

/--
The reason for the holes `holes` of the body search when each calls a comparison of the
contract registry or an `ofNat` or `ofInt` extern, in a body that the contract route does not
take: the callees, their `lean.h` functions (the `@[extern]` names), which the lowered unit
defines (`ToClight.natCompareBodies`, `ToClight.ofNatBodies`, `ToClight.ofIntBodies`), and the
bodies that the contract route takes (`ContractLine.check`). It is `none` when `holes` is empty,
a hole calls no such function, or a hole calls an `ofBitVec` extern (`Source.Model.ofBitVecNames`).
-/
def holeReason? (holes : List (Code .impure)) : CoreM (Option String) := do
  let some callees := holes.mapM contractCallee? | return none
  if callees.isEmpty then return none
  if callees.any (Source.Model.ofBitVecNames.contains <| Source.canonical ·) then return none
  let env ← getEnv
  let distinct := callees.foldl (fun seen name => if seen.contains name then seen else
    seen ++ [name]) []
  let names := ", ".intercalate (distinct.map fun name => s!"`{name}`")
  let symbols := ", ".intercalate (distinct.map fun name =>
    s!"`{(getExternNameFor env `c name).getD name.toString}`")
  let ofNat := distinct.filter fun name =>
    (Source.Model.ofNatNames ++ Source.Model.ofIntNames).contains (Source.canonical name)
  let ofInt := distinct.any fun name => Source.Model.ofIntNames.contains (Source.canonical name)
  let (extern, externs) := if ofInt then
      ("an `ofInt` extern (`Source.Model.ofIntNames`)",
        "`ofNat` or `ofInt` externs (`Source.Model.ofNatNames`, `Source.Model.ofIntNames`)")
    else ("an `ofNat` extern (`Source.Model.ofNatNames`)",
      "`ofNat` externs (`Source.Model.ofNatNames`)")
  let ofNatBodies := if ofInt then "`ToClight.ofNatBodies`, `ToClight.ofIntBodies`"
    else "`ToClight.ofNatBodies`"
  let (calls, comparison, place) := if holes.length == 1 then
      ("the hole calls", "a comparison", "it")
    else ("the holes call", "comparisons", "each of them")
  let (registry, bodies) :=
    if ofNat.isEmpty then
      (s!"{comparison} of the contract registry (`CallResultType.contractNames`)",
        "`ToClight.natCompareBodies`")
    else if ofNat.length == distinct.length then
      (if distinct.length == 1 then extern else externs, ofNatBodies)
    else
      (s!"comparisons of the contract registry (`CallResultType.contractNames`) and {externs}",
        s!"`ToClight.natCompareBodies`, {ofNatBodies}")
  let runs := if distinct.length == 1 then "it has a call run" else "they have call runs"
  return some s!"{calls} {names}, {registry}: the lowered unit defines {symbols} \
    ({bodies}), but {runs} only under the memory-reading invariant \
    (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies \
    that pass `ContractLine.check` (lets of erased values, projections, literals other than \
    strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no \
    declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and \
    `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and \
    `unreachable`s) or, in a body without a header \
    comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, \
    `ContractLine.checkCounted` (the same with increments of any count and scalar setters), \
    which this body does not; the search with node checks leaves a hole at {place} or above it"

end Contract

end CertiLean.Tactic.Certify
