/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Certify

/-!
# The blockers of the module route, for `certify --blockers`

With `--blockers`, the JSON report of `certify` gives each function the nodes of its impure LCNF
body that the module route of the validator has no case for (`blockers?`), together with those of
the bodies of the definitions of the module that the module route would take as its members: the
definitions the body reaches by full applications, in the order of a breadth-first search
(`Module.members?`). The report also gives a record for each body of the module that the compiler
made (`auxiliaryNames`), with the verdict of certify's routes on every one but the boxed entries
(`decided`).

A node is a blocker (`BlockerClass`) when the witness search of the module route without node
checks (`Body.search` with `checkNodes := false`, as `Module.holeFree` runs it, the members and the
functions of the header table that the line route takes as call targets) leaves a hole at it,
when it is an increment or a decrement that no counted route takes (below), when it
is a `cases` block whose discriminant is not a byte (`checkCases`, the check of the search with
node checks), or when it is a full application of its own function with an argument that is
neither a variable nor an erased argument of a parameter of the erased or the void type, which the
line route that the members must take rejects (`selfCallsCheck`). A full application of a
declaration of the module with a parameter of type `lcVoid` is a blocker when it is a self call,
when the declaration is an extern, or when an argument at a parameter that is not void is not a
variable: the body validator takes the other calls of a member at its void parameters in the body
of another member (`BodyModule.checkPresentCallAt`, `BodyReadyWith.ordinaryMemberCall`).

A `let` of a natural literal at least `UInt32.size` is a blocker of its own class
(`bigNatLiteral`): the search without node checks steps it as a value, and the node check of the
search with node checks rejects it (`BodyProfile.checkValue`).

An increment that is not persistent and adds at most `0x10000` is not a blocker: the counted route
takes it on the module route. Its search is the one of the module route without node checks at
`counted = true` (`Counted.takesCalls`, `Module.holeFreeAt`), and its node check
`BodyModule.checkAt` at `counted = true` takes such an increment under a profile with the counts of
the ownership header (`BodyProfile.counts`), as `BodyReadyWith.inc` states. A decrement by one
that is not persistent and has no known layout is not a blocker: the contract module route takes it
(`BodyModule.checkAtWith` at `drops = true`), for an owned object of any kind
(`EndToEnd.ReleasedModuleCallRefinesOver`). Any other decrement that is not persistent is a blocker
of the class `rc`, as is an increment that adds more.

A partial application of a function with more parameters than arguments and fewer than `2 ^ 16` is
not a blocker, nor is the application of a variable to between one and `closureMaxArgs` arguments
with an object result: the counted route takes both between the other nodes of the bodies of a
module, by the witness nodes `pap` and `apply` of the body validator (`Counted.certifyApplied`,
`BodyModule.validateApplied`). That validator has `drops = false`, and the contract module route has
no `apply` node: with an application or a partial application in one of the bodies, every
nonpersistent decrement of the module is a blocker of the class `rc` (`Scope.releases`). Join points
are blockers of the class `jp`. The source model has a step only for an application that passes all
the remaining arguments of a closure object of total arity at most 16.

`contractCall` means that a registered runtime row or a dedicated contract route covers the
target. A row supplies a rule for the call. The validator still checks its signature, the
body and the applicable memory invariant. `contractCallee` identifies a local callee with
such a call. A function of the ordinary line header needs no contract blocker.

The walk is a diagnostic and is not trusted: it proves nothing, and no verdict reads it. Unlike the
search, which stops at a hole, it goes on past each blocker into the rest of the body and into
every alternative of a `cases` block. The functions of the header table are approximated by their
rows and the narrow conversions (`headerRowFunctions`), without the evaluation of the C file that
`Calls.lineHeaders` reads.
-/

public meta section

namespace CertiLeanCertify.Blockers

open Lean
open Lean.Compiler.LCNF
open CertiLean.Tactic.Certify

/-- The class of a node that the module route has no case for. -/
inductive BlockerClass where
  /-- A full application of a function of the module that has no impure LCNF declaration in the
  module and is not external. -/
  | call
  /-- A full application of a function of another module that is not external. -/
  | otherModuleCall
  /-- A full application of an external function that has neither a header row of the line route
  nor a conversion body (`headerRowFunctions`) and is not a call of the contract route
  (`contractCall`). -/
  | externCall
  /-- A call with a registered row or a dedicated contract route. -/
  | contractCall
  /-- A call of a local declaration with a `contractCall` in its body. -/
  | contractCallee
  /-- A full application of the function of the body itself with an argument that is not a
  variable, unless it has one argument per parameter, each a variable or an erased argument of a
  parameter of the erased or the void type (`selfArgumentsCovered`; the class `voidParameter`
  reports such a call of a declaration with a `void` parameter unless `selfTailVoidCovered` takes
  it). The module route takes the other
  self calls, and the self tail module route those in tail position
  (`EndToEnd.Closing.selfTailCall`), in place or through temporaries, in every member of the
  module. -/
  | selfCall
  /-- A full application without arguments of a closed term that the compiler extracted, a
  constant whose name has a component that starts with `_closed_`. -/
  | closedRead
  /-- A full application without arguments of another constant. -/
  | constantRead
  /-- A partial application of a function of the module with no parameter left or at least `2 ^ 16`
  parameters, or of a function that is neither of the module nor a compiled one of another
  module. -/
  | pap
  /-- An application of a variable to no argument or to more than `closureMaxArgs`. -/
  | closureApplication
  /-- A decrement that is not persistent and is not by one or has a known layout, or an increment
  that is not persistent and adds more than `0x10000`. -/
  | rc
  /-- A `cases` block whose discriminant is not a byte. -/
  | cases
  /-- A join point or a jump. -/
  | jp
  /-- Any other node: a `let` of a value the search has no case for, a store, a tag update, a
  deallocation, a local function, or an alternative of a pure body. -/
  | other
  /-- A full application of a declaration of the module that has a parameter of type `lcVoid`,
  such as the world token of `IO`, `BaseIO` and `ST` code, which the emitter leaves out of the C
  call: a call of the body's own declaration that is not a self tail call with the erased argument
  at every void parameter (`selfTailVoidCovered`), a call of an extern declaration, or a call whose
  argument at some parameter that is not void is not a variable (`memberArgumentsCovered`). The
  body validator takes the other calls of a member in the body of another member, from the
  arguments that the C function takes (`BodyModule.checkPresentCallAt`,
  `BodyReadyWith.ordinaryMemberCall`), and the self tail module route the self tail calls
  that pass the erased argument at every void parameter (`SelfTailVoidErased`). A body with such a
  parameter and no such call is no
  blocker: the entry of a generated callee binds only its other parameters in the C function
  (`EndToEnd.Closing.Input.cParameters`). -/
  | voidParameter
  /-- A `let` of a natural literal at least `UInt32.size`. The emitter calls `lean_uint64_to_nat`
  below `UInt64.size` and `lean_cstr_to_nat` on the decimal string of the literal from that bound
  on (`Direct.emitLiteralValue`). The node check of a natural-literal `let`
  (`BodyProfile.checkValue`) takes only literals below `UInt32.size`, emitted with
  `lean_unsigned_to_nat`; no body validator steps the others. -/
  | bigNatLiteral

/-- The name of a class in the JSON report. -/
def BlockerClass.text : BlockerClass → String
  | .call => "call"
  | .otherModuleCall => "otherModuleCall"
  | .externCall => "externCall"
  | .contractCall => "contractCall"
  | .contractCallee => "contractCallee"
  | .selfCall => "selfCall"
  | .closedRead => "closedRead"
  | .constantRead => "constantRead"
  | .pap => "pap"
  | .closureApplication => "closureApplication"
  | .rc => "rc"
  | .cases => "cases"
  | .jp => "jp"
  | .other => "other"
  | .voidParameter => "voidParameter"
  | .bigNatLiteral => "bigNatLiteral"

/-- A node of a body that the module route has no case for: the declaration whose body has it,
its class and its text. -/
structure Blocker where
  body : Name
  kind : BlockerClass
  node : String

/-- The JSON of a blocker. -/
def Blocker.json (blocker : Blocker) : Json :=
  Json.mkObj [("body", toString blocker.body), ("class", blocker.kind.text),
    ("node", blocker.node)]

/-- What the walk reads of the module: its impure LCNF declarations, which names are constants of
other modules, which are external, and the functions with a header row or a conversion body of the
line route. -/
structure Scope where
  /-- The impure LCNF declarations of the module. -/
  declarations : PHashMap Name (Decl .impure)
  /-- Whether a name is a constant of another module. -/
  imported : Name → Bool
  /-- The number of parameters of a compiled function of another module, by its impure signature. -/
  importedArity? : Name → Option Nat
  /-- Whether a name is a function implemented by an external function. -/
  external : Name → Bool
  /-- The functions with a header row or a conversion body of the line route
  (`headerRowFunctions`). -/
  headerFunctions : NameSet
  /-- Whether a nonpersistent decrement by one without a known layout is no blocker. `blockers?`
  turns it off for a module with a closure application or a partial application. -/
  releases : Bool := true
  /-- Direct contract externs and the Lean callers of runtime helpers. -/
  contractFunctions : NameSet := {}
  /-- Counted operations that match the compiled signature and call site. -/
  tableCall : Name → Array (Arg .impure) → Expr → Bool := fun _ _ _ => false

open CertiLean.Source.Model in
/-- Index the counted tables once, including foreign calls whose answers and
interleavings are relations. The lookup says nothing about determinism. -/
private def countedRows : NameMap (String × List Bool × Option Name) := Id.run do
  let mut rows := {}
  for op in ArrayOp.all do
    rows := rows.insert op.name (op.symbol, op.dropped, op.resultScalar)
  for op in NatCallOp.all do
    rows := rows.insert op.name (op.symbol, List.replicate op.arity false, none)
  for op in [ExactOp.nat, ExactOp.int] do
    rows := rows.insert op.name (op.symbol, op.dropped, none)
  for kind in CallFamily.kinds do
    for op in kind.all do
      rows := rows.insert (kind.name op) (kind.symbol op, kind.dropped op, kind.resultScalar op)
  return rows

open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC in
/-- Match the parts of `checkExternCall` available before lowering the caller.
The validator still checks the C declaration, argument types and memory model. -/
private def countedCall (env : Environment) (name : Name) (args : Array (Arg .impure))
    (type : Expr) : Bool := Id.run do
  let some (symbol, dropped, scalar) := countedRows.find? name | return false
  let some sig := getSigCore? env impureSigExt name | return false
  return args.size == dropped.length && getExternNameFor env `c name == some symbol &&
    sig.params.toList.map (fun p => p.type.isVoid || p.type.isErased) == dropped &&
    (presentBy dropped args.toList).all isVariableArgument &&
    match scalar with
    | some n => isConstType n type
    | none => decide (Direct.ofImpureType? type = some Surface.CType.leanObjectPointer)

/-- The functions that `Calls.lineHeaders` can take as call targets, the disjuncts of
`Header.ExternLink`: the functions of the header rows of `env` (`Tactic.Header.headerRows`) that
have a row of the source model (`Source.rowOf?`) and whose symbol has a Clight definition in
`UIntHeaderClight.definitions`, and the names of `Source.externNames` with a conversion body
over `LP64ClightContext.sourceIdentifier` (`Clight1Literal.uintToNatFunctions`, the narrow
conversions `UIntN.toNat` and their aliases `UIntN.toBitVec`), with the header's
`lean_usize_to_nat` (`Clight1Literal.usizeToNatFunctions`, `USize.toNat` and its alias
`USize.toBitVec`) or with the body of `lean_uint64_to_nat` of the lowered file
(`Clight1Literal.uint64ToNatFunctions`, `UInt64.toNat` and its alias `UInt64.toBitVec`). A name
outside `externNames` is its own canonical name (`Source.canonical_of_not_mem`), so these are all
the names with a conversion body. -/
def headerRowFunctions (env : Environment) : NameSet :=
  let rows := (CertiLean.Tactic.Header.rowExtension.getState env).foldl (init := {})
    fun functions row =>
      if (CertiLean.Source.rowOf? row.function).isSome &&
          CertiLean.EmitC.UIntHeaderClight.definitions.any (·.symbol == row.symbol) then
        functions.insert row.function
      else functions
  CertiLean.Source.externNames.foldl (init := rows) fun functions name =>
    if (CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uintToNatFunctions
        CertiLean.EmitC.LP64ClightContext.sourceIdentifier name).isSome ||
        (CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.usizeToNatFunctions
          name).isSome ||
        (CertiLean.CompCert.V318.Concrete.Runtime.Clight1Literal.uint64ToNatFunctions
          name).isSome then
      functions.insert name
    else functions

/-- The scope of the module of `moduleEnv` with the impure LCNF declarations `declarations` and
the header rows of `headerEnv`. -/
def Scope.of (moduleEnv headerEnv : Environment) (declarations : PHashMap Name (Decl .impure)) :
    Scope where
  declarations
  imported name := (moduleEnv.getModuleIdxFor? name).isSome
  importedArity? name :=
    (getSigCore? moduleEnv impureSigExt name).map (·.params.size)
  external name := isExtern moduleEnv name || (getExternNameFor moduleEnv `c name).isSome
  headerFunctions := headerRowFunctions headerEnv
  tableCall := countedCall moduleEnv
  contractFunctions := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registeredFunctions headerEnv

/-- Whether a component of `name` starts with `_closed_`. -/
def closedName (name : Name) : Bool :=
  name.components.any fun component => match component with
    | .str _ text => text.startsWith "_closed_"
    | _ => false

/-- Whether `cases` passes the discriminant test of the search with node checks (`checkCases`)
when its discriminant has the type `type?`: a byte. -/
def byteCases (type? : Option Expr) (cases : Cases .impure) : Bool :=
  match type? with
  | some type =>
      if CertiLean.EmitC.SemanticBridge.caseAlternativesUseSwitch cases.alts.toList then
        match CertiLean.EmitC.Direct.ofImpureType? type with
        | some .uint8 => true
        | _ => false
      else CertiLean.CompCert.V318.Concrete.Runtime.isConstType ``UInt8 type
  | none => false

/-- The body after the stores into the fields of `target` that follow its constructor, which the
search takes with the constructor (`ScalarSetChain.strip`). -/
partial def stripSetters (target : FVarId) : Code .impure → Code .impure
  | code@(.sset fvarId _ _ _ _ next _) | code@(.uset fvarId _ _ next _) =>
      if fvarId == target then stripSetters target next else code
  | code => code

/-- Direct and transitive diagnostics use the same rows and wrappers. -/
private def Scope.contractCall (scope : Scope) (code : Code .impure) : Bool := Id.run do
  let .let decl _ := code | return false
  let .fap name args := decl.value | return false
  if scope.headerFunctions.contains name then return false
  return scope.contractFunctions.contains name ||
    scope.tableCall name args decl.type ||
    (CertiLean.CompCert.V318.Concrete.Runtime.Contract.ObjectTagNat.functions
      CertiLean.EmitC.LP64ClightContext.sourceIdentifier name).isSome ||
    (Contract.contractCallee? code <|> Calls.natToIntCallee? code <|>
      (Calls.natArithCall? code).map (·.2) <|> (Calls.intArithCall? code).map (·.2)).isSome

/-- Inspect every alternative of a local callee for contract calls. -/
partial def Scope.callsContract (scope : Scope) : Code .impure → Bool
  | code@(.let _ next) => scope.contractCall code || scope.callsContract next
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .del _ next _ | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => scope.callsContract next
  | .fun declaration next _ | .jp declaration next =>
      scope.callsContract declaration.value || scope.callsContract next
  | .cases cases => cases.alts.any fun alternative => scope.callsContract alternative.getCode
  | .jmp .. | .return _ | .unreach _ => false

/-- Whether every argument of a self call of `body` with the arguments `arguments` is a variable,
or the call has one argument per parameter of `body`, each a variable or an erased argument of a
parameter of the erased or the void type: the test of the line route
(`EndToEnd.Closing.callArgumentsCheck`, which `Closing.selfCallsCheck` runs at every self call).
The class `voidParameter` reports the call of a declaration with a `void` parameter, unless
`selfTailVoidCovered` takes it. -/
def selfArgumentsCovered (scope : Scope) (body : Name) (arguments : Array (Arg .impure)) : Bool :=
  arguments.toList.all (· matches .fvar _) ||
    CertiLean.EndToEnd.Closing.callArgumentsCheck
      (((scope.declarations.find? body).map (·.params.toList)).getD []) arguments.toList

/-- Whether a call of the declaration `declaration` with the arguments `arguments` has one argument
per parameter and a variable at every parameter that is not of type `lcVoid`: the arguments that the
body validator asks of the call of a member at its void parameters
(`BodyModule.checkPresentCallAt`), whose C function takes the arguments at the other parameters. -/
def memberArgumentsCovered (declaration : Decl .impure) (arguments : Array (Arg .impure)) : Bool :=
  declaration.params.size == arguments.size &&
    (CertiLean.CompCert.V318.Concrete.Runtime.presentEntries (·.type.isVoid)
        declaration.params.toList arguments.toList).all
      CertiLean.CompCert.V318.Concrete.Runtime.isVariableArgument

/-- Whether `let declaration; next` is a self tail call of `body` (`EndToEnd.Closing.selfTailCall`)
with one argument per parameter of `body` and the erased argument at every parameter of type
`lcVoid`, a type that the emitter gives the C type `lean_object *`: the void parameters of a self
tail call that the self tail module route takes (`SelfTailVoidErased`, the parameters that the
emitter assigns no C parameter). A variable at a void parameter is not covered. -/
def selfTailVoidCovered (scope : Scope) (body : Name) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  CertiLean.EndToEnd.Closing.selfTailCall body declaration next &&
    match declaration.value, scope.declarations.find? body with
    | .fap _ arguments, some callee =>
        callee.params.size == arguments.size &&
          (callee.params.toList.zip arguments.toList).all fun (parameter, argument) =>
            !parameter.type.isVoid ||
              ((argument matches .erased) &&
                decide (CertiLean.EmitC.Direct.ofImpureType? parameter.type =
                  some CertiLean.EmitC.Surface.CType.leanObjectPointer))
    | _, _ => false

/-- Whether the declaration `name` of the module has a parameter of type `lcVoid`. -/
def hasVoidParameter (scope : Scope) (name : Name) : Bool :=
  ((scope.declarations.find? name).map fun declaration =>
    declaration.params.any (·.type.isVoid)).getD false

/-- The state of the walk: the blockers found, and the declarations of the module that the
walked bodies call by full applications with arguments, in order. -/
abbrev WalkM := StateM (Array Blocker × Array Name)

/-- The blockers of the body `code` of the declaration `body`, every node walked, with the names
`names` and the types `types` of the variables in scope; the declarations of the module with an
impure LCNF body that it calls are pushed to the second component of the state. -/
partial def walk (scope : Scope) (body : Name) (names : List (FVarId × Name))
    (types : List (FVarId × Expr)) (code : Code .impure) : WalkM Unit := do
  let block (kind : BlockerClass) (suffix : String := "") : WalkM Unit :=
    modify fun (blockers, reached) =>
      (blockers.push { body, kind, node := codeText names code ++ suffix }, reached)
  let reach (name : Name) : WalkM Unit :=
    modify fun (blockers, reached) => (blockers, reached.push name)
  match code with
  | .let declaration next =>
      let names' := (declaration.fvarId, declaration.binderName) :: names
      let types' := (declaration.fvarId, declaration.type) :: types
      let headerCall (name : Name) : WalkM Unit :=
        if scope.contractCall code then block .contractCall
        else unless scope.headerFunctions.contains name do block .externCall
      let mut next := next
      match declaration.value with
      | .fap name arguments =>
          if arguments.isEmpty then
            block (if closedName name then .closedRead else .constantRead)
          else if name == body then
            if hasVoidParameter scope body && !selfTailVoidCovered scope body declaration next then
              block .voidParameter
            if !selfArgumentsCovered scope body arguments then block .selfCall
          else
            match scope.declarations.find? name with
            | some declaration =>
                match declaration.value with
                | .code callee =>
                    if hasVoidParameter scope name &&
                        !memberArgumentsCovered declaration arguments then
                      block .voidParameter
                    if scope.callsContract callee then block .contractCallee
                    reach name
                | .extern _ =>
                    if hasVoidParameter scope name then block .voidParameter
                    headerCall name
            | none =>
                if scope.external name then headerCall name
                else if scope.imported name then block .otherModuleCall
                else block .call
      | .ctor .. => next := stripSetters declaration.fvarId next
      | .lit (.nat literal) => unless literal < UInt32.size do block .bigNatLiteral
      | .lit _ | .erased | .box .. | .unbox _ | .oproj .. => pure ()
      | .pap name arguments =>
          let covered := match scope.declarations.find? name with
            | some target => arguments.size < target.params.size && target.params.size < 2 ^ 16
            | none => (scope.importedArity? name).any fun arity =>
                arguments.size < arity && arity < 2 ^ 16
          unless covered do block .pap
      | .fvar _ arguments =>
          unless 0 < arguments.size &&
              arguments.size ≤ CertiLean.EmitC.RuntimeHeaderClight.closureMaxArgs &&
              CertiLean.EmitC.Direct.isObjectType declaration.type do
            block .closureApplication
      | .uproj .. | .sproj .. | .reset .. | .reuse .. | .isShared _ | .proj .. | .const .. =>
          block .other
      walk scope body names' types' next
  | .jp declaration next =>
      block .jp
      let parameters := declaration.params.toList
      walk scope body (parameters.map (fun p => (p.fvarId, p.binderName)) ++ names)
        (parameters.map (fun p => (p.fvarId, p.type)) ++ types) declaration.value
      walk scope body names types next
  | .jmp .. => block .jp
  | .fun declaration next _ =>
      block .other
      walk scope body names types declaration.value
      walk scope body names types next
  | .cases cases =>
      unless byteCases (types.lookup cases.discr) cases do
        block .cases
      for alternative in cases.alts do
        match alternative with
        | .alt _ _ code _ =>
            let node := s!"a pure alternative of {codeText names (.cases cases)}"
            modify fun (blockers, reached) =>
              (blockers.push { body, kind := .other, node }, reached)
            walk scope body names types code
        | .ctorAlt _ code _ | .default code => walk scope body names types code
  | .return _ | .unreach _ => pure ()
  | .inc _ count _ persistent next _ =>
      unless persistent || count ≤ 0x10000 do block .rc s!" (by {count}, not persistent)"
      walk scope body names types next
  | .dec _ count _ persistent objects next _ =>
      unless persistent || scope.releases && count == 1 && objects.isNone do
        block .rc s!" (by {count}, not persistent)"
      walk scope body names types next
  | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ | .oset _ _ _ next _ | .setTag _ _ next _
  | .del _ next _ =>
      block .other
      walk scope body names types next

/-- The blockers of the module route for the declaration `name`: those of its impure LCNF body and
of the bodies of the declarations of the module it reaches by full applications with arguments,
each walked once, in the order of a breadth-first search (`Module.members?`). When one of these
bodies has a closure application or a partial application, they are walked with every nonpersistent
decrement as a blocker (`Scope.releases`): no route takes both. `none` when the module has no impure
LCNF body of `name`. -/
def blockers? (scope : Scope) (name : Name) : Option (Array Blocker) := Id.run do
  let some declaration := scope.declarations.find? name | return none
  let .code _ := declaration.value | return none
  let (blockers, bodies) := search scope
  unless bodies.any fun code =>
      Counted.appliesAnywhere code || !(Module.codePartialApplications code).isEmpty do
    return some blockers
  return some (search { scope with releases := false }).1
where
  /-- The blockers at `scope`, and the bodies walked. -/
  search (scope : Scope) : Array Blocker × Array (Code .impure) := Id.run do
    let mut blockers : Array Blocker := #[]
    let mut bodies : Array (Code .impure) := #[]
    let mut reached : NameSet := NameSet.empty.insert name
    let mut pending : Array Name := #[name]
    let mut position := 0
    while h : position < pending.size do
      let member := pending[position]
      position := position + 1
      let some declaration := scope.declarations.find? member | continue
      let .code code := declaration.value | continue
      bodies := bodies.push code
      let parameters := declaration.params.toList
      let ((), (found, calls)) := (walk scope member
        (parameters.map fun p => (p.fvarId, p.binderName))
        (parameters.map fun p => (p.fvarId, p.type)) code).run (#[], #[])
      blockers := blockers ++ found
      for call in calls do
        unless reached.contains call do
          reached := reached.insert call
          pending := pending.push call
    return (blockers, bodies)

/-- The JSON of the blockers of a declaration: the array of `Blocker.json`, or `null` when the
module has no impure LCNF body of it. -/
def blockersJson : Option (Array Blocker) → Json
  | some blockers => Json.arr (blockers.map Blocker.json)
  | none => Json.null

/-- The bodies of the module that the compiler made: the names of the impure LCNF declarations
`declarations` that are not among the reported functions `functions`, in name order. -/
def auxiliaryNames (declarations : PHashMap Name (Decl .impure)) (functions : Array Name) :
    Array Name :=
  let reported : NameSet := functions.foldl (·.insert ·) {}
  ((declarations.toArray.map (·.1)).filter (!reported.contains ·)).qsort Name.lt

/-- Whether `certify --blockers` decides the auxiliary `name` with its routes: every auxiliary
but a boxed entry (last component `_boxed`), whose body boxes and unboxes around a call of another
body. On `Std.Data.DTreeMap.Internal.Queries` the decisions on its 159 boxed entries took 365 s,
more than the 197 s of its 138 reported functions, and those on its 276 other auxiliaries 60 s. -/
def decided : Name → Bool
  | .str _ "_boxed" => false
  | _ => true

end CertiLeanCertify.Blockers
