/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.EnumTag
public meta import CertiLean.Contract.Runtime.DispatcherExternals
public meta import CertiLean.Tactic.Certify.Nat.ToIntCalls

public import CertiLean.Contract.Rows.EnumTag
public import CertiLean.Contract.Rows.Int.Arith
public import CertiLean.Contract.Rows.Nat.ToInt
public import CertiLean.Contract.Rows.UIntOfNat
public import CertiLean.Tactic.Certify.Call.Graph
public import CertiLean.Tactic.Certify.Nat.ToIntCalls

/-!
# The nodes of the call route at the dispatcher

Under the inline-closure header (`Config.lp64InlineClosure`), `lean_unbox` is an internal function
of the header (`Clight1Header.unboxFunction`), so the `Int` functions of `lean.h` that the lowered
file defines have `Computes` theorems on small arguments at every runtime that includes the
adapted `lean_is_scalar`:

* `lean_nat_to_int`, the C function of `Int.ofNat`
  (`Tactic.Header.NatToInt.computes_natToInt_small`, on `n < 2 ^ 31`);
* `lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le`, the C functions of `Int.decEq`,
  `Int.decLt` and `Int.decLe` (`Tactic.Header.NatCompare.computes_intDec_small`, on two
  `Source.Model.IntSmall` values);
* `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le`, the C functions of `Nat.decEq`,
  `Nat.decLt` and `Nat.decLe` (`Tactic.Header.NatCompare.computes_natTest_small`, on two `Nat`s
  below `Source.Model.bound`);
* `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul`, the C functions of `Int.neg`,
  `Int.add`, `Int.sub` and `Int.mul` (`Tactic.Header.IntArith.computes_intNeg_small` and
  `Tactic.Header.IntArith.computes_intBinary_small`, on `Source.Model.IntSmall` arguments with an
  `IntSmall` result);
* `lean_int8_to_int`, `lean_int16_to_int` and `lean_int32_to_int`, the C functions of
  `Int8.toInt`, `Int16.toInt` and `Int32.toInt` (`Tactic.Header.IntArith.computes_intToInt`, on
  every value);
* `lean_int8_of_nat`, `lean_int16_of_nat`, `lean_int32_of_nat` and `lean_int64_of_nat`, the C
  functions of `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat` and `Int64.ofNat`
  (`Tactic.Header.IntArith.computes_intOfNat_small`, on `n < 2 ^ 63`), and their unsigned
  counterparts (`Tactic.Header.UIntOfNat.computes_uintOfNat_small`, on the same domain).

`dispatcherNodes` gives the call route a header node for each of them that a lowered body calls,
whose row's theorem takes, by parameter name (`HeaderNode.premises`), the identifiers of its slice,
the call targets of the functions its body calls (`targetProof`, with the membership of a lowered
definition, `Closing.Input.lowered_mem`, or of a definition of the inline-closure header,
`Closing.Input.inlineHeader_mem`) and the `lean_is_scalar` layer of `EndToEnd.dispatcher`
(`dataRuntimeIncludes_dispatcher`); and an external node for `lean_dec` on a tagged scalar
(`EndToEnd.dispatcher_taggedDec`). Their theorems are at the runtime that includes the layer, so
the route states its `Computes` theorems at `EndToEnd.dispatcher` of the program
(`Calls.computesTheoremAt` at `runtime? := some (dispatcher program)`), and its total
(`dispatcherTotal`) is total correctness at the dispatcher (`Calls.layeredTotal`), over the functions that
the root reaches (`Calls.reachedFunctions`) and the externals they call: those of
`EndToEnd.dispatcherExternals` and the big-number functions of `lean.h` (`calledBignums`). The
nodes are general: one per family, for every program whose lowered file defines the functions at
the identifiers of their rows.
-/

public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The definitions of the program of an input under the inline-closure header that the call
route at the dispatcher looks up: those of the header and of the lowered file of
`evaluation`. -/
def dispatcherDefinitions (evaluation : Evaluation) : List (Clight.Ident × Clight.GlobDef) :=
  inlineHeaderDefinitions ++ evaluation.lowered.definitions

/-- Whether the definition `input` (a `Closing.Input`) is `Closing.Input.ofChecks` at
`inlineClosure = true`, the input of the call route under the inline-closure header
(`callsInputOf`). -/
def inlineInput (input : Name) : MetaM Bool := do
  let some info := (← getEnv).find? input | return false
  let some value := info.value? | return false
  return value.isAppOfArity ``Closing.Input.ofChecks 7 && (value.getArg! 2).isConstOf ``Bool.true

/-- The definition at `identifier` of the program of `input`, a `Closing.Input` of `evaluation` at
`inlineClosure = true` that is not filtered, with the proof of
`(identifier, definition) ∈ input.program.input.definitions`: a definition of the lowered file
(`Closing.Input.lowered_mem`) or of the inline-closure header (`Closing.Input.inlineHeader_mem`;
the kernel checks the lookup and the two flags by `Eq.refl`). -/
def dispatcherMember? (evaluation : Evaluation) (input : Expr) (identifier : Clight.Ident) :
    MetaM (Option (Clight.GlobDef × Expr)) := do
  if let some definition := evaluation.lowered.definitions.lookup identifier then
    return some (definition, ← loweredMember input identifier definition)
  let some definition := inlineHeaderDefinitions.lookup identifier | return none
  let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
    (quote definition))
  return some (definition, mkAppN (mkConst ``Closing.Input.inlineHeader_mem)
    #[input, quote identifier, quote definition, ← mkEqRefl (mkConst ``Bool.true), found,
      ← mkEqRefl (mkConst ``Bool.false)])

/-- The proof of the premise `domain`, a `CallTarget program caller identifier callee` or an
`ExternalTarget program caller identifier …` of the call of `identifier` in `caller`: the
distinct definition names `namesNodup` of the program, the membership of `dispatcherMember?` and
the absence of `identifier` among the parameters and locals of `caller` by `decide`; with
`member?`, that membership proof instead of the one of `dispatcherMember?`. -/
def targetProof (evaluation : Evaluation) (input namesNodup : Expr) (identifier : Clight.Ident)
    (domain : Expr) (member? : Option Expr := none) : MetaM Expr := do
  let domain ← instantiateMVars domain
  let constructor ← if domain.isAppOfArity ``CertiLean.Runtime.Header.Inline.CallTarget 4 then
      pure ``CertiLean.Runtime.Header.Inline.CallTarget.mk
    else if domain.isAppOfArity ``CertiLean.Runtime.Header.Inline.ExternalTarget 7 then
      pure ``CertiLean.Runtime.Header.Inline.ExternalTarget.mk
    else throwError "the premise {← ppExpr domain} is not a call target"
  let member ← match member? with
    | some member => pure member
    | none => do
      let some (_, member) ← dispatcherMember? evaluation input identifier
        | throwError "the program defines no function at {identifierText identifier}"
      pure member
  let caller := domain.getArg! 1
  let absent ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[mkConst ``Clight.Ident,
        mkConst ``Clight.CType],
      ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Clight.Function.parameters) caller,
        mkApp (mkConst ``Clight.Function.variables) caller]], quote identifier]))
  return mkAppN (mkConst constructor) (domain.getAppArgs ++ #[namesNodup, member, absent])

/-- The proof of the premise `domain`, an implication `c.fastPath = .int → p`: `fun h => proof p`
when the fast path is `.int` (`fast`), and otherwise `False.elim` of `Bool.false_ne_true` at
`congrArg FastPath.isInt h` (the kernel reduces `c.fastPath` to `.word`). -/
def guardedProof (fast : Bool) (proof : Expr → MetaM Expr) (domain : Expr) : MetaM Expr := do
  let .forallE name hypothesis body _ := ← instantiateMVars domain
    | throwError "the premise {← ppExpr domain} is not an implication"
  withLocalDeclD name hypothesis fun h => do
    let target := body.instantiate1 h
    let value ← if fast then proof target else do
      let some (_, left, right) := hypothesis.eq?
        | throwError "the premise {← ppExpr domain} is not about an equation"
      let isInt := mkConst ``NatCompareClight.FastPath.isInt
      let congruence := mkApp6 (mkConst ``congrArg [1, 1])
        (mkConst ``NatCompareClight.FastPath) (mkConst ``Bool) left right isInt h
      pure (mkApp2 (mkConst ``False.elim [Level.zero]) target
        (mkApp (mkConst ``Bool.false_ne_true) congruence))
    mkLambdaFVars #[h] value

/-- The proof of the premise `domain`, an equation `a = b` that holds by `Eq.refl` (the kernel
reduces `a` to `b`), such as `c.domain = .int` for an `Int` comparison. -/
def reflProof (domain : Expr) : MetaM Expr := do
  let some (_, _, right) := (← instantiateMVars domain).eq?
    | throwError "the premise {← ppExpr domain} is not an equation"
  mkExpectedTypeHint (← mkEqRefl right) domain

/-- The proof of `IsScalarRuntimeLayer.Includes (dispatcher program)`: the `lean_is_scalar` layer
of the dispatcher (`dataRuntimeIncludes_dispatcher`). -/
def dispatcherIsScalar (program : Expr) : MetaM Expr :=
  mkAppM ``CompCert.V318.Concrete.Runtime.DataRuntimeIncludes.isScalar
    #[mkApp (mkConst ``EndToEnd.dataRuntimeIncludes_dispatcher) program]

/-- The identifiers of the inline header of the generated programs,
`GeneratedMainInlineHeader.identifiers`, over whose `lean_object *` the lowered file defines the
`Int` functions of `lean.h`. -/
def inlineHeaderIdsE : Expr :=
  mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers

/-- The node of `lean_nat_to_int` at the dispatcher when a lowered body of `evaluation` calls it
(`bodiesCall`) and the lowered file defines it as an internal function: its row names `Int.ofNat`
and `Tactic.Header.NatToInt.computes_natToInt_small`, whose identifiers are
`Contract.IntOfNat.lp64Identifiers` and whose call targets are the adapted `lean_is_scalar` and the
`lean_unbox` of the inline-closure header (`targetProof`), over `input`, whose program `program`
has the distinct definition names `namesNodup`. -/
def natToIntDispatcherNode? (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (Option HeaderNode) := do
  let identifier := LP64ClightContext.sourceIdentifier NatToIntClight.symbol
  unless bodiesCall evaluation identifier do return none
  let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
    | return none
  let ids := CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers
  return some {
    identifier, function
    row := { function := ``Int.ofNat, symbol := NatToIntClight.symbol
             computes := ``Tactic.Header.NatToInt.computes_natToInt_small }
    identifiers := []
    member := ← loweredMember input identifier (.function (.internal function))
    premises := [
      (`ids, fun _ => pure natToIntIdsE),
      (`headerIds, fun _ => pure inlineHeaderIdsE),
      (`isScalarTarget, targetProof evaluation input namesNodup ids.isScalar),
      (`unboxTarget, targetProof evaluation input namesNodup ids.unbox),
      (`isScalar, fun _ => dispatcherIsScalar program)] }

/-- The hypotheses on the runtime interface `runtime` of the `Computes` theorems of a call route
with a node of `natToIntContractNode?`: a ghost `ghost`, the contracts of the registry at it
(`ContractLayer.Includes runtime ghost`) and the adapted `lean_is_scalar`
(`IsScalarRuntimeLayer.Includes runtime`), for `computesTheoremAt`. -/
def contractRuntimePremises : List (Name × (Expr → Array Expr → MetaM Expr)) :=
  [(`ghost, fun _ _ => pure (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost)),
   (`contracts, fun runtime bound => pure (mkApp2
      (mkConst ``CompCert.V318.Concrete.Runtime.ContractLayer.Includes) runtime bound[0]!)),
   (`isScalar, fun runtime _ => pure (mkApp
      (mkConst ``CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer.Includes) runtime))]

/-- The proof of the premise `domain`, `Unbox.UnboxCall program runtime caller identifier pointer`
of a call of the header's external `lean_unbox` under the LP64 header: `UnboxCall.external` at
the ghost of the hypothesis `ContractLayer.Includes runtime ghost` of the local context
(`assumptionProof`), with the call target of `targetProof` at the membership of the header's
external (`unboxHeaderMember`). -/
def externalUnboxProof (evaluation : Evaluation) (input namesNodup : Expr)
    (identifier : Clight.Ident) (domain : Expr) : MetaM Expr := do
  let domain ← whnfR (← instantiateMVars domain)
  unless domain.isAppOfArity ``Tactic.Header.Unbox.UnboxCall 5 do
    throwError "the premise {← ppExpr domain} is not a call of lean_unbox"
  let arguments := domain.getAppArgs
  let ghost ← mkFreshExprMVar (mkConst ``CompCert.V318.Concrete.Runtime.MpzGhost)
  let contracts ← assumptionProof
    (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.ContractLayer.Includes) arguments[1]! ghost)
  let ghost ← instantiateMVars ghost
  let constructor := mkAppN (mkConst ``Tactic.Header.Unbox.UnboxCall.external) (arguments.push ghost)
  let .forallE _ targetType _ _ ← whnfR (← inferType constructor)
    | throwError "unexpected statement of UnboxCall.external"
  let target ← targetProof evaluation input namesNodup identifier targetType
    (some (← unboxHeaderMember input identifier))
  return mkApp2 constructor target contracts

/-- The node of `lean_nat_to_int` under the LP64 header when a lowered body of `evaluation` calls
it (`bodiesCall`) and the lowered file defines it as an internal function: its row names
`Int.ofNat` and `Tactic.Header.NatToInt.computes_natToInt_small_of` at the identifiers
`Contract.IntOfNat.lp64Identifiers` and the pointer type `NatComparison.objectPointer`, whose call
targets are the adapted `lean_is_scalar` of the lowered file (`targetProof`) and the header's
external `lean_unbox` (`externalUnboxProof`), at a runtime interface with the hypotheses of
`contractRuntimePremises` (the contracts and `lean_is_scalar` by `assumptionProof`), over
`input`, whose program has the distinct definition names `namesNodup`. With `inline`, under the
inline-closure header: `Tactic.Header.NatToInt.computes_natToInt_small` at the internal `lean_unbox`
of the header (`targetProof`), as `natToIntDispatcherNode?`, with the adapted `lean_is_scalar` of
the runtime interface by `assumptionProof` in place of the dispatcher's. -/
def natToIntContractNode? (evaluation : Evaluation) (input namesNodup : Expr)
    (inline : Bool := false) : MetaM (Option HeaderNode) := do
  let identifier := LP64ClightContext.sourceIdentifier NatToIntClight.symbol
  unless bodiesCall evaluation identifier do return none
  let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
    | return none
  let ids := CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers
  if inline then
    return some {
      identifier, function
      row := { function := ``Int.ofNat, symbol := NatToIntClight.symbol
               computes := ``Tactic.Header.NatToInt.computes_natToInt_small }
      identifiers := []
      member := ← loweredMember input identifier (.function (.internal function))
      premises := [
        (`ids, fun _ => pure natToIntIdsE),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`isScalarTarget, targetProof evaluation input namesNodup ids.isScalar),
        (`unboxTarget, targetProof evaluation input namesNodup ids.unbox),
        (`isScalar, assumptionProof)] }
  let pointer ← whnf (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.objectPointer)
  unless pointer.isAppOfArity ``Clight.CType.pointer 2 do
    throwError "NatComparison.objectPointer is no pointer type"
  return some {
    identifier, function
    row := { function := ``Int.ofNat, symbol := NatToIntClight.symbol
             computes := ``Tactic.Header.NatToInt.computes_natToInt_small_of }
    identifiers := []
    member := ← loweredMember input identifier (.function (.internal function))
    premises := [
      (`ids, fun _ => pure natToIntIdsE),
      (`element, fun _ => pure (pointer.getArg! 0)),
      (`attr, fun _ => pure (pointer.getArg! 1)),
      (`isScalarTarget, targetProof evaluation input namesNodup ids.isScalar),
      (`unbox, externalUnboxProof evaluation input namesNodup ids.unbox),
      (`isScalar, assumptionProof)] }

/-- The Lean decision of an `Int` comparison of the registry: `Int.decEq`, `Int.decLt` or
`Int.decLe`. -/
def intDecision? : CompCert.V318.Concrete.Runtime.Contract.NatComparison → Option Name
  | .intEq => some ``Int.decEq
  | .intLt => some ``Int.decLt
  | .intLe => some ``Int.decLe
  | _ => none

/-- The nodes of the `dec` wrappers of the `Int` comparisons of the registry
(`lean_int_dec_eq`, `lean_int_dec_lt`, `lean_int_dec_le`) at the dispatcher that a lowered body of
`evaluation` calls and the lowered file defines: each row names the Lean decision
(`intDecision?`) and `Tactic.Header.NatCompare.computes_intDec_small`, at the comparison and the
identifiers of its slice (`NatCompareClight.identifiersIn`), with the call targets of its compare
function, of the adapted `lean_is_scalar` and, for the fast path `.int`, of `lean_scalar_to_int`
and the `lean_unbox` of the inline-closure header (`targetProof`; `guardedProof` otherwise). -/
def intDecDispatcherNodes (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (List HeaderNode) := do
  let mut nodes := #[]
  for (comparison, clight) in contractComparisons do
    let some decision := intDecision? comparison | continue
    let dec := LP64ClightContext.sourceIdentifier clight.dec
    unless bodiesCall evaluation dec do continue
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup dec
      | continue
    let .ok ids := NatCompareClight.identifiersIn LP64ClightContext.context clight | continue
    let fast := comparison.fastPath.isInt
    let target := targetProof evaluation input namesNodup
    nodes := nodes.push {
      identifier := dec, function
      row := { function := decision, symbol := clight.dec
               computes := ``Tactic.Header.NatCompare.computes_intDec_small }
      identifiers := []
      member := ← loweredMember input dec (.function (.internal function))
      premises := [
        (`c, fun _ => pure (quoteComparison comparison)),
        (`ids, fun _ => pure (quoteIdentifiers ids)),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`int, reflProof),
        (`compareTarget, target ids.compare),
        (`isScalarTarget, target ids.isScalar),
        (`scalarToIntTarget, guardedProof fast (target ids.scalarToInt)),
        (`unboxTarget, guardedProof fast (target ids.unbox)),
        (`isScalar, fun _ => dispatcherIsScalar program),
        (`firstInt_ne_secondInt, guardedProof fast mkDecideProof)] }
  return nodes.toList

/-- The nodes of the `dec` wrappers of the `Nat` comparisons of the registry (`lean_nat_dec_eq`,
`lean_nat_dec_lt`, `lean_nat_dec_le`) at the dispatcher that a lowered body of `evaluation` calls
and the lowered file defines: each row names the Lean decision (`NatComparison.source`) and
`Tactic.Header.NatCompare.computes_natTest_small`, at the comparison and the identifiers of its
slice (`NatCompareClight.identifiersIn`), with the call targets of its compare function and of the
adapted `lean_is_scalar` (`targetProof`). -/
def natDecDispatcherNodes (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (List HeaderNode) := do
  let mut nodes := #[]
  for (comparison, clight) in contractComparisons do
    unless comparison.domain matches .nat do continue
    let dec := LP64ClightContext.sourceIdentifier clight.dec
    unless bodiesCall evaluation dec do continue
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup dec
      | continue
    let .ok ids := NatCompareClight.identifiersIn LP64ClightContext.context clight | continue
    let target := targetProof evaluation input namesNodup
    nodes := nodes.push {
      identifier := dec, function
      row := { function := comparison.source, symbol := clight.dec
               computes := ``Tactic.Header.NatCompare.computes_natTest_small }
      identifiers := []
      member := ← loweredMember input dec (.function (.internal function))
      premises := [
        (`c, fun _ => pure (quoteComparison comparison)),
        (`ids, fun _ => pure (quoteIdentifiers ids)),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`nat, reflProof),
        (`compareTarget, target ids.compare),
        (`isScalarTarget, target ids.isScalar),
        (`isScalar, fun _ => dispatcherIsScalar program)] }
  return nodes.toList

/-- The identifiers of the `Int` arithmetic functions of `lean.h` (`IntArithClight.Identifiers`),
quoted. -/
def quoteIntArithIdentifiers (ids : IntArithClight.Identifiers) : Expr :=
  mkAppN (mkConst ``IntArithClight.Identifiers.mk)
    #[quote ids.isScalar, quote ids.scalarToInt64, quote ids.int64ToInt, quote ids.box,
      quote ids.bigInt64ToInt, quote ids.value, quote ids.argument, quote ids.first,
      quote ids.second, quote ids.boxTemporary, quote ids.bigTemporary,
      quote ids.minimumTemporary, quote ids.bothTemporary, quote ids.maximumTemporary,
      quote ids.firstLongTemporary, quote ids.secondLongTemporary, quote ids.resultTemporary,
      quote ids.callTemporary, quote ids.firstScalarTemporary, quote ids.scalarsTemporary,
      quote ids.secondScalarTemporary]

/-- The identifiers of the initialization slice of the runtime header
(`InitializationHeaderClight.Identifiers`: `lean_box` and the functions of `lean_io_result_mk_ok`),
quoted. -/
def quoteInitializationIdentifiers (ids : InitializationHeaderClight.Identifiers) : Expr :=
  mkAppN (mkConst ``InitializationHeaderClight.Identifiers.mk)
    #[quote ids.box, quote ids.boxParameter, quote ids.mkOk, quote ids.mkOkParameter,
      quote ids.mkOkResult, quote ids.mkOkAllocTemporary, quote ids.allocCtor, quote ids.ctorSet]

/-- The Lean function of an `Int` arithmetic function of `lean.h` (`Int.neg`, `Int.add`, `Int.sub`
or `Int.mul`), its header row (`Tactic.Header.IntArith.computes_intNeg_small` or
`Tactic.Header.IntArith.computes_intBinary_small`) and the premise `operation` of the binary row,
quoted; none for the division functions, which have no row at the dispatcher. -/
def intArithRow : IntArithClight.Kind → Option (Name × Name × List (Name × (Expr → MetaM Expr)))
  | .neg => some (``Int.neg, ``Tactic.Header.IntArith.computes_intNeg_small, [])
  | .binary operation =>
    let (function, constructor) := match operation with
      | .add => (``Int.add, ``IntArithClight.Operation.add)
      | .sub => (``Int.sub, ``IntArithClight.Operation.sub)
      | .mul => (``Int.mul, ``IntArithClight.Operation.mul)
    some (function, ``Tactic.Header.IntArith.computes_intBinary_small,
      [(`operation, fun _ => pure (mkConst constructor))])
  | .division _ => none

/-- The nodes of `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul` (the kinds of
`IntArithClight.Kind.all` with a row of `intArithRow`) at the dispatcher that a lowered body of
`evaluation` calls and the lowered file defines as internal functions: each row names the Lean
function and the header row of `intArithRow`, at the identifiers that the lowering gives the slice
(`IntArithClight.identifiersIn`) and the C names of `lean_scalar_to_int64`
(`OfNatClight.scalarToInt64Definition`: `lean_unbox`, its parameter `a` and its temporary), with
the call targets of the adapted `lean_is_scalar`, of `lean_scalar_to_int64`, of the `lean_unbox` of
the inline-closure header, of `lean_int64_to_int` and of the `lean_box` of the inline-closure
header, at the identifiers of the initialization slice (`RuntimeHeaderClight.identifiers`)
(`targetProof`), over `input`, whose program `program` has the distinct definition names
`namesNodup`. -/
def intArithDispatcherNodes (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (List HeaderNode) := do
  let .ok ids := IntArithClight.identifiersIn LP64ClightContext.context | return []
  let .ok boxIds := RuntimeHeaderClight.identifiers LP64ClightContext.context | return []
  let unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  let target := targetProof evaluation input namesNodup
  let mut nodes := #[]
  for kind in IntArithClight.Kind.all do
    let some (lean, computes, operation) := intArithRow kind | continue
    let identifier := LP64ClightContext.sourceIdentifier kind.symbol
    unless bodiesCall evaluation identifier do continue
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
      | continue
    nodes := nodes.push {
      identifier, function
      row := { function := lean, symbol := kind.symbol, computes }
      identifiers := []
      member := ← loweredMember input identifier (.function (.internal function))
      premises := operation ++ [
        (`ids, fun _ => pure (quoteIntArithIdentifiers ids)),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`boxIds, fun _ => pure (quoteInitializationIdentifiers boxIds)),
        (`big, fun _ => pure (quote (LP64ClightContext.sourceIdentifier kind.bigName))),
        (`scalarUnbox, fun _ => pure (quote unbox)),
        (`scalarArgument, fun _ => pure (quote (LP64ClightContext.sourceIdentifier "a"))),
        (`scalarTemporary, fun _ =>
          pure (quote (LP64ClightContext.sourceIdentifier UIntHeaderClight.temporaryName))),
        (`isScalarTarget, target ids.isScalar),
        (`scalarToInt64Target, target ids.scalarToInt64),
        (`unboxTarget, target unbox),
        (`int64ToIntTarget, target ids.int64ToInt),
        (`boxTarget, target ids.box),
        (`boxPointer, reflProof),
        (`isScalar, fun _ => dispatcherIsScalar program)] }
  return nodes.toList

/-- The Lean function of a conversion `lean_intN_to_int` of `lean.h` (`Int8.toInt`, `Int16.toInt` or
`Int32.toInt`) and the premise `signed` of its header row
(`Tactic.Header.IntArith.computes_intToInt`), quoted. -/
def toIntRow : IntArithClight.Signed → Name × Name
  | .int8 => (``Int8.toInt, ``IntArithClight.Signed.int8)
  | .int16 => (``Int16.toInt, ``IntArithClight.Signed.int16)
  | .int32 => (``Int32.toInt, ``IntArithClight.Signed.int32)

/-- The nodes of `lean_int8_to_int`, `lean_int16_to_int` and `lean_int32_to_int`
(`IntArithClight.Signed.all`) at the dispatcher that a lowered body of `evaluation` calls and the
lowered file defines as internal functions: each row names the Lean function of `toIntRow` and
`Tactic.Header.IntArith.computes_intToInt`, at the signed type, the identifiers that the lowering
gives the slice (`IntArithClight.identifiersIn`) and the C name of the local `arg`
(`IntArithClight.toIntVariableName`), with the call targets of `lean_int64_to_int` and of the
`lean_box` of the inline-closure header, at the identifiers of the initialization slice
(`RuntimeHeaderClight.identifiers`) (`targetProof`), over `input`, whose program has the distinct
definition names `namesNodup`. A row takes the premises its theorem names
(`headerApplication`). -/
def toIntDispatcherNodes (evaluation : Evaluation) (input namesNodup : Expr) :
    MetaM (List HeaderNode) := do
  let .ok ids := IntArithClight.identifiersIn LP64ClightContext.context | return []
  let .ok boxIds := RuntimeHeaderClight.identifiers LP64ClightContext.context | return []
  let target := targetProof evaluation input namesNodup
  let mut nodes := #[]
  for signed in IntArithClight.Signed.all do
    let identifier := LP64ClightContext.sourceIdentifier signed.symbol
    unless bodiesCall evaluation identifier do continue
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
      | continue
    let (lean, constructor) := toIntRow signed
    nodes := nodes.push {
      identifier, function
      row := { function := lean, symbol := signed.symbol
               computes := ``Tactic.Header.IntArith.computes_intToInt }
      identifiers := []
      member := ← loweredMember input identifier (.function (.internal function))
      premises := [
        (`signed, fun _ => pure (mkConst constructor)),
        (`ids, fun _ => pure (quoteIntArithIdentifiers ids)),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`boxIds, fun _ => pure (quoteInitializationIdentifiers boxIds)),
        (`arg, fun _ =>
          pure (quote (LP64ClightContext.sourceIdentifier IntArithClight.toIntVariableName))),
        (`int64ToIntTarget, target ids.int64ToInt),
        (`boxTarget, target ids.box),
        (`boxPointer, reflProof)] }
  return nodes.toList

/-- The kinds of `lean_intN_of_nat` with a node at the dispatcher, with the Lean function of
each: `lean_int8_of_nat`, `lean_int16_of_nat`, `lean_int32_of_nat` and `lean_int64_of_nat`.
`lean_isize_of_nat` has none: the `USize` word of `ISize.ofNat n` is `n` modulo
`2 ^ System.Platform.numBits`, which the kernel does not reduce to the `int64_t` word of
`Contract.OfNat.resultValue`. -/
def intOfNatKinds : List (Source.ScalarKind × Name) :=
  [(.uint8, ``Int8.ofNat), (.uint16, ``Int16.ofNat), (.uint32, ``Int32.ofNat),
    (.uint64, ``Int64.ofNat)]

/-- Signed and unsigned fixed-width conversions have the same scalar and
unbox premises. Keep each symbol paired with its own computation theorem.
The platform-sized conversions additionally need a target width proof. -/
private def ofNatRows (includeUnsigned : Bool) : List (Source.ScalarKind × Name × String × Name) :=
  intOfNatKinds.flatMap fun (kind, signed) =>
    let clight := CompCert.V318.Concrete.Runtime.Contract.OfNat.clightKind kind
    let intRow := (kind, signed, clight.intSymbol, ``Tactic.Header.IntArith.computes_intOfNat_small)
    if includeUnsigned then
      [intRow, (kind, kind.ofNatName false, clight.symbol,
        ``Tactic.Header.UIntOfNat.computes_uintOfNat_small)]
    else [intRow]

/-- Local recordings expose the contract declarations. Imported and linked
recordings can also use unsigned conversions at the dispatcher. Check the same
condition before selecting the inline header and before constructing the rows. -/
private def importedRecording (env : Environment) (evaluation : Evaluation) : Bool :=
  evaluation.definitions.any fun d => (env.getModuleIdxFor? d.declaration.name).isSome

/-- Attach a proof to each fixed-width conversion found in the lowered program.
The call site supplies the tagged natural and its smallness proof. -/
def intOfNatDispatcherNodes (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (List HeaderNode) := do
  let target := targetProof evaluation input namesNodup
  let mut nodes := #[]
  let imported := importedRecording (← getEnv) evaluation
  for (kind, lean, symbol, computes) in ofNatRows imported do
    let clight := CompCert.V318.Concrete.Runtime.Contract.OfNat.clightKind kind
    let identifier := LP64ClightContext.sourceIdentifier symbol
    unless bodiesCall evaluation identifier do continue
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
      | continue
    let ids := OfNatClight.identifiersOf clight
      (UIntHeaderClight.identifierOf LP64ClightContext.context)
    nodes := nodes.push {
      identifier, function
      row := { function := lean, symbol, computes }
      identifiers := []
      member := ← loweredMember input identifier (.function (.internal function))
      premises := [
        (`kind, fun _ => pure (quoteScalarKind kind)),
        (`ids, fun _ => pure (quoteOfNatIdentifiers ids)),
        (`headerIds, fun _ => pure inlineHeaderIdsE),
        (`isScalarTarget, target ids.isScalar),
        (`unboxTarget, target ids.unbox),
        (`isScalar, fun _ => dispatcherIsScalar program)] }
  return nodes.toList

/-- The C symbols at which a call in a lowered body puts the body at the dispatcher
(`bodiesCallDispatcher`, the route choice of `Tactic.Certify.certifyRecordedCostingWithRoots`):
`lean_nat_to_int` (`natToIntDispatcherNode?`), the `Int` arithmetic of `IntArithClight.Kind.all`
with a row of `intArithRow` (`intArithDispatcherNodes`), the conversions of
`IntArithClight.Signed.all` (`toIntDispatcherNodes`) and the conversions of `ofNatRows`
(`intOfNatDispatcherNodes`). -/
private def dispatcherSymbolsFor (includeUnsigned : Bool) : List String :=
  NatToIntClight.symbol ::
    IntArithClight.Kind.all.filterMap (fun kind => (intArithRow kind).map fun _ => kind.symbol) ++
    IntArithClight.Signed.all.map (·.symbol) ++
    (ofNatRows includeUnsigned).map fun (_, _, symbol, _) => symbol

/-- All dispatcher symbols, including conversions available for imported bodies. -/
def dispatcherSymbols : List String := dispatcherSymbolsFor true

private def localDispatcherSymbols := dispatcherSymbolsFor false

/-- Skip unsupported rows before the cost of a full inline-header evaluation. -/
def bodiesCallDispatcher (evaluation : Evaluation) (env? : Option Environment := none) : Bool :=
  let symbols := if env?.all (importedRecording · evaluation) then
      dispatcherSymbols else localDispatcherSymbols
  symbols.any fun symbol => bodiesCall evaluation (LP64ClightContext.sourceIdentifier symbol)

/-- The C symbols of the `dec` wrappers of the `Nat` comparisons of the registry
(`natDecDispatcherNodes`): `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le`. -/
def natDecSymbols : List String :=
  contractComparisons.filterMap fun (comparison, clight) =>
    if comparison.domain matches .nat then some clight.dec else none

/-- Whether a lowered body of `evaluation` calls one of `natDecSymbols` (`bodiesCall`), the route
choice of `Tactic.Certify.certifyRecordedCostingWithRoots` for a body that the closure route does not
take. -/
def bodiesCallNatDec (evaluation : Evaluation) : Bool :=
  natDecSymbols.any fun symbol =>
    bodiesCall evaluation (LP64ClightContext.sourceIdentifier symbol)

/-- The external node of `lean_dec` at the dispatcher, when a lowered body of `evaluation` calls it
and the program of `input` defines it as the external `lean_dec` of the reference-count layer
(`dispatcherMember?`): a call on the tagged scalar `lean_box(n)` returns no value
(`Value.undefined`) by `EndToEnd.dispatcher_taggedDec`. -/
def decDispatcherNode? (evaluation : Evaluation) (input program : Expr) :
    MetaM (Option ExternalNode) := do
  let identifier := LP64ClightContext.sourceIdentifier "lean_dec"
  unless bodiesCall evaluation identifier do return none
  let some (definition, member) ← dispatcherMember? evaluation input identifier | return none
  let .function (.external externalFunction argumentTypes resultType convention) := definition
    | return none
  unless externalFunction ==
      CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.unaryExternal
        LP64ClightContext.context "lean_dec" do
    return none
  return some {
    identifier, externalFunction, argumentTypes, resultType, convention, member
    call := fun entries => do
      let [entry] := entries | throwError "lean_dec takes one argument"
      let some n := taggedNat? entry.value
        | outsideDerivation m!"the argument of lean_dec is not the tagged scalar of a known Nat"
      return (mkConst ``Concrete.Value.undefined,
        mkApp2 (mkConst ``EndToEnd.dispatcher_taggedDec) program n) }

/-- The internal LP64 box body on a byte. The instruction argument is checked by the existing
C cast proof, and the lowered file must not redefine the header's symbol. This node is selected
only alongside the called, exact object-tag wrapper. -/
def enumBoxDispatcherNode? (evaluation : Evaluation) (input : Expr) :
    MetaM (Option HeaderNode) := do
  let symbol := "lean_box"
  let identifier := LP64ClightContext.sourceIdentifier symbol
  let tagIdentifier := LP64ClightContext.sourceIdentifier "lean_obj_tag_nat"
  unless bodiesCall evaluation identifier && bodiesCall evaluation tagIdentifier &&
      (evaluation.lowered.definitions.lookup identifier).isNone &&
      (evaluation.lowered.definitions.lookup
        (LP64ClightContext.sourceIdentifier "lean_obj_tag")).isNone do return none
  let some (.function (.internal tagFunction)) :=
      evaluation.lowered.definitions.lookup tagIdentifier | return none
  unless quote tagFunction == quote (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier) do
    return none
  let some (.function (.internal function), member) ← dispatcherMember? evaluation input identifier
    | return none
  unless quote function == quote Tactic.Header.EnumTag.boxFunction do return none
  return some {
    identifier, function, member, identifiers := []
    row := { function := ``UInt8.toNat, symbol
             computes := ``Tactic.Header.EnumTag.box_computes } }

/-- The lowered object-tag wrapper on an immediate Nat. The exact wrapper, complete header
slice and dispatcher inclusion are checked independently of the caller's own call target. -/
def enumTagDispatcherNode? (evaluation : Evaluation) (input program namesNodup : Expr) :
    MetaM (Option HeaderNode) := do
  let symbol := "lean_obj_tag_nat"
  let identifier := LP64ClightContext.sourceIdentifier symbol
  unless bodiesCall evaluation identifier do return none
  let some (.function (.internal function)) := evaluation.lowered.definitions.lookup identifier
    | return none
  unless quote function == quote (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier) do
    return none
  unless (evaluation.lowered.definitions.lookup
      (LP64ClightContext.sourceIdentifier "lean_box")).isNone &&
      (evaluation.lowered.definitions.lookup
        (LP64ClightContext.sourceIdentifier "lean_obj_tag")).isNone do return none
  let slice := mkAppN (mkConst ``Tactic.Header.EnumTag.input_slice)
    #[input, ← mkEqRefl (mkConst ``Bool.true), namesNodup]
  return some {
    identifier, function, identifiers := []
    member := ← loweredMember input identifier (.function (.internal function))
    row := { function := ``Tactic.Header.EnumTag.tagPayload, symbol
             computes := ``Tactic.Header.EnumTag.tagged_computes }
    premises := [
      (`slice, fun _ => pure slice),
      (`isScalar, fun _ => dispatcherIsScalar program)] }

/-- The header nodes and the external nodes of the call route at the dispatcher for the lowered
file of `evaluation` over `input` (`natToIntDispatcherNode?`, `intDecDispatcherNodes`,
`natDecDispatcherNodes`, `intArithDispatcherNodes`, `toIntDispatcherNodes`,
`intOfNatDispatcherNodes`, `decDispatcherNode?`), whose program `program` has the distinct
definition names `namesNodup`, without a node at an identifier of `headers`; none when `input` is
filtered or no node of `lean_nat_to_int`, of an `Int` or `Nat` comparison, of an `Int` arithmetic
function, of a `lean_intN_to_int` or of a signed or unsigned conversion from `Nat` is taken. -/
def dispatcherNodes (evaluation : Evaluation) (input program namesNodup : Expr)
    (headers : List HeaderNode) : MetaM (List HeaderNode × List ExternalNode) := do
  unless ← isDefEq (mkApp (mkConst ``Closing.Input.filtered) input) (mkConst ``Bool.false) do
    return ([], [])
  let nodes := ((← natToIntDispatcherNode? evaluation input program namesNodup).toList ++
      (← intDecDispatcherNodes evaluation input program namesNodup) ++
      (← natDecDispatcherNodes evaluation input program namesNodup) ++
      (← intArithDispatcherNodes evaluation input program namesNodup) ++
      (← toIntDispatcherNodes evaluation input namesNodup) ++
      (← intOfNatDispatcherNodes evaluation input program namesNodup) ++
      (← enumBoxDispatcherNode? evaluation input).toList ++
      (← enumTagDispatcherNode? evaluation input program namesNodup).toList).filter fun node =>
    !headers.any (·.identifier == node.identifier)
  if nodes.isEmpty then return ([], [])
  return (nodes, (← decDispatcherNode? evaluation input program).toList)

/-- The external functions that the functions `functions` of the program with the definitions
`definitions` call (`Clight.Statement.calleeIdentifiers`) outside `EndToEnd.dispatcherExternals`,
each once: big-number functions of `lean.h` (`EndToEnd.bignumExternal`). It fails at any other
external function. -/
def calledBignums (definitions : List (Clight.Ident × Clight.GlobDef))
    (functions : List Clight.Ident) : MetaM (List Clight.ExternalFunction) := do
  let mut bignums : Array Clight.ExternalFunction := #[]
  for identifier in functions do
    let some (.function (.internal function)) := definitions.lookup identifier | continue
    for callee in function.body.calleeIdentifiers do
      let some (.function (.external external _ _ _)) := definitions.lookup callee | continue
      if dispatcherExternals.contains external || bignums.contains external then continue
      unless bignumExternal external do
        throwError "the function {identifierText identifier} calls the external function \
          {identifierText callee}, which is neither an external of the dispatcher \
          (`EndToEnd.dispatcherExternals`) nor a big-number function of lean.h \
          (`EndToEnd.bignumExternal`)"
      bignums := bignums.push external
  return bignums.toList

/-- The total correctness claim at the dispatcher of the root `target` of a call graph of `evaluation`
under the inline-closure header, in the program `program` with the distinct definition names
`namesNodup`, on its Clight function `functionE` for the function `fn`, from `computes`, the proof
of `∀ a, Computes program (dispatcher program) function …` (`Calls.computesTheoremAt` at
`runtime? := some (dispatcher program)`): `Calls.layeredTotal` over the functions that the root
reaches in the definitions of the program (`dispatcherDefinitions`, `Calls.reachedFunctions`) and
the big-number externals they call (`calledBignums`). -/
def dispatcherTotal (evaluation : Evaluation) (program namesNodup : Expr) (target : Node)
    (functionE fn computes : Expr) : MetaM Expr := do
  let definitions := dispatcherDefinitions evaluation
  let functions := reachedFunctions definitions target.identifier
  let bignums ← calledBignums definitions functions
  layeredTotal program namesNodup functions bignums target functionE fn computes

end CertiLean.Tactic.Certify.Calls
