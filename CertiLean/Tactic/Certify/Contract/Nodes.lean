/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.FilteredInput
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Tactic.Certify.Module
public import CertiLean.ToClight.Identifier

/-!
# The call targets of the contract route of `certify`

The definitions of a lowered C file that the call route of `certify`
(`Tactic.Certify.Calls.callsReturn`) and the module route call through the runtime contracts, as
nodes with their call targets and slices: the comparisons of `Nat` and `Int` whose `dec` wrappers
the lowered file defines (`ContractNode`, `contractSelection`), the `lean_uintN_of_nat` and
`lean_intN_of_nat` functions (`OfNatNode`, `ofNatSelection`) and the `lean_intN_of_int`
functions (`OfIntNode`, `ofIntSelection`); and `quote`, the quoted term of a value with
identifiers, by which they and the call route quote Clight values.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline

/-- The quoted term of a value with identifiers, as in the evaluation literal
(`Quote.quoteSourceIdentifiers`). -/
def quote {α : Type} [ToExpr α] (value : α) : Expr :=
  Quote.quoteSourceIdentifiers (toExpr value)

/-- The definitions of the inline-closure header (`Config.lp64InlineClosure.header`), none when
it does not assemble. -/
def inlineHeaderDefinitions : List (Clight.Ident × Clight.GlobDef) :=
  match Config.lp64InlineClosure.header with
  | .ok header => header.definitions
  | .error _ => []

/-! ## The contract route

The call targets of the comparisons whose `dec` wrappers the lowered file defines
(`ToClight.natCompareBodies`), for `Closing.Input.CalleeEntryReady.contractCallRefines_linked`:
the selection and identifiers of the comparisons of `Closing.ContractSelection`, the call targets
over `Closing.Input.contractFunctionsTied` and the slices of the selected comparisons
(`Contract.NatComparison.Slice`, the field `comparisons` of `Closing.ContractSelection.Slices`). -/

/-- A comparison whose `dec` wrapper the lowered file of an evaluation defines: the comparison
of the registry, its `NatCompareClight` comparison, the identifier and Clight function of the
wrapper, the identifiers of its slice (`NatCompareClight.identifiersIn
LP64ClightContext.context`) and the membership proofs over a `Closing.Input` of the `dec`, the
`is_scalar`, the `lean_nat_big_*` and the compare definitions, and the proof of its `int` facts
(`intSlice`). -/
structure ContractNode where
  comparison : CompCert.V318.Concrete.Runtime.Contract.NatComparison
  clight : NatCompareClight.Comparison
  dec : Clight.Ident
  function : Clight.Function
  ids : NatCompareClight.Identifiers
  member : Expr
  isScalarMember : Expr
  bigMember : Expr
  compareMember : Expr
  int : Expr

/-- The identifiers of a slice, quoted. -/
def quoteIdentifiers (ids : NatCompareClight.Identifiers) : Expr :=
  mkAppN (mkConst ``NatCompareClight.Identifiers.mk)
    #[quote ids.isScalar, quote ids.big, quote ids.compare, quote ids.first, quote ids.second,
      quote ids.callTemporary, quote ids.firstScalarTemporary, quote ids.bothTemporary,
      quote ids.secondScalarTemporary, quote ids.scalarToInt, quote ids.unbox,
      quote ids.firstIntTemporary, quote ids.secondIntTemporary]

/-- A comparison of the registry, quoted. -/
def quoteComparison : CompCert.V318.Concrete.Runtime.Contract.NatComparison → Expr
  | .eq => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.eq
  | .lt => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.lt
  | .le => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.le
  | .intEq => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.intEq
  | .intLt => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.intLt
  | .intLe => mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.intLe

/-- The comparisons of the registry with their `NatCompareClight` comparisons. -/
def contractComparisons :
    List (CompCert.V318.Concrete.Runtime.Contract.NatComparison × NatCompareClight.Comparison) :=
  List.zip CompCert.V318.Concrete.Runtime.Contract.NatComparison.all NatCompareClight.comparisons

/-- The proof of `Kept (identifier, definition)`: the definition is none that another file of a
program may replace. The kernel checks that it is neither a declaration nor the initializer of a
module (`Clight.GlobDef.isKept`); a declared function has its C name in `contractSymbols`, at the
position that the proof gives. -/
def keptProof (identifier : Clight.Ident) (definition : Clight.GlobDef) : MetaM Expr := do
  let entry := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Clight.Ident) (mkConst ``Clight.GlobDef)
    (quote identifier) (quote definition)
  if definition.isKept then
    let final ← mkEq (mkApp (mkConst ``Clight.GlobDef.isKept) (quote definition))
      (mkConst ``Bool.true)
    return mkApp3 (mkConst ``Or.inl) final (mkApp (mkConst ``IsRuntime) entry)
      (← mkEqRefl (mkConst ``Bool.true))
  let .function (.external (.external symbol signature) arguments result convention) := definition
    | throwError "the lowered file only declares a constant of another file"
  let some position := contractSymbols.idxOf? symbol
    | throwError "`{symbol}` is not a runtime function of `{.ofConstName ``contractSymbols}`"
  let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``String) (toExpr symbol))
  let listed := mkAppN (mkConst ``List.mem_of_getElem? [0])
    #[mkConst ``String, mkConst ``contractSymbols, mkNatLit position, toExpr symbol, found]
  return mkAppN (mkConst ``Kept.contract) #[quote identifier, toExpr symbol, quote signature,
    quote arguments, quote result, quote convention, listed]

/-- The proof of `(identifier, definition) ∈ input.program.input.definitions` for a definition of
the lowered file of `input` that no other file of a program replaces (`Closing.Input.lowered_mem`
with `keptProof`; the kernel checks the lookup). -/
def loweredMember (input : Expr) (identifier : Clight.Ident) (definition : Clight.GlobDef) :
    MetaM Expr := do
  let found ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
    (quote definition))
  return mkAppN (mkConst ``Closing.Input.lowered_mem)
    #[input, quote identifier, quote definition, found, ← keptProof identifier definition]

/-- A checked membership in the LP64 header, retaining only definitions
absent from the lowered unit when the input uses a filtered header. -/
def headerMember (input : Expr) (symbol : Clight.Ident) (definition : Clight.GlobDef) :
    MetaM Expr := do
  let unfiltered ← isDefEq (mkApp (mkConst ``Closing.Input.filtered) input) (mkConst ``Bool.false)
  return mkAppN (mkConst (if unfiltered then ``Closing.Input.header_mem
      else ``Closing.Input.header_mem_of_kept))
    #[input, quote symbol, quote definition, ← mkEqRefl (mkConst ``Bool.false),
      ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
        (quote definition)), ← mkEqRefl (mkConst ``Bool.false)]

/-- The proof of `(unbox, lean_unbox) ∈ input.program.input.definitions` for the external
`lean_unbox` of the LP64 header (`RuntimeHeaderClight.externalFundef` at
`Contract.unboxEntry.spec`) at the identifier `unbox` of an input with `inlineClosure = false`:
`Closing.Input.header_mem` when `input.filtered` is `false` by `isDefEq` (`Closing.Input.ofChecks`),
and `Closing.Input.header_mem_of_kept` otherwise (the filtered input
`Closing.Input.ofDefinedChecks`, whose lowered unit does not define `lean_unbox`); the kernel checks
the lookup and the last premise by `Eq.refl`. -/
def unboxHeaderMember (input : Expr) (unbox : Clight.Ident) : MetaM Expr := do
  let definition : Clight.GlobDef := .function (RuntimeHeaderClight.externalFundef
    LP64ClightContext.context CompCert.V318.Concrete.Runtime.Contract.unboxEntry.spec)
  headerMember input unbox definition

/-- The proof of `Contract.NatComparison.UnboxMember input.program unbox`, the `lean_unbox` that
the lowered `lean_scalar_to_int` calls: under the LP64 header (not `inline`),
`UnboxMember.external` of the header's external (`unboxHeaderMember`); under the inline-closure
header, when the input is not filtered and the header defines a function at `unbox`,
`UnboxMember.internal` at `Program.GeneratedMainInlineHeader.identifiers` with the membership of
that definition (`Closing.Input.inlineHeader_mem`; the kernel checks the lookup, the two flags and
that the definition is `Clight1Header.unboxFunction` of those identifiers); `none` otherwise. -/
def unboxMember? (input : Expr) (unbox : Clight.Ident) (inline : Bool) :
    MetaM (Option Expr) := do
  let program := mkApp (mkConst ``Closing.Input.program) input
  unless inline do
    return some (mkAppN
      (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.UnboxMember.external)
      #[program, quote unbox, ← unboxHeaderMember input unbox])
  unless ← isDefEq (mkApp (mkConst ``Closing.Input.filtered) input) (mkConst ``Bool.false) do
    return none
  let some definition := inlineHeaderDefinitions.lookup unbox | return none
  let member := mkAppN (mkConst ``Closing.Input.inlineHeader_mem)
    #[input, quote unbox, quote definition, ← mkEqRefl (mkConst ``Bool.true),
      ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
        (quote definition)), ← mkEqRefl (mkConst ``Bool.false)]
  return some (mkAppN
    (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.UnboxMember.internal)
    #[program, quote unbox,
      mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers,
      ← mkEqRefl (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.objectPointer),
      member])

/-- The proof of `c.fastPath = .int → IntSlice input.program ids` at the comparison `c` and the
identifiers `ids`: `IntSlice.of_word` without the lowered `lean_scalar_to_int`; with it
(`int?`: its definition and the proof of the `lean_unbox` it calls, `unboxMember?`),
`IntSlice.mk` with its membership (`Closing.Input.lowered_mem`), that proof and the distinctness
facts by `decide`. -/
def intSlice (input : Expr) (c : CompCert.V318.Concrete.Runtime.Contract.NatComparison)
    (ids : NatCompareClight.Identifiers) (int? : Option (Clight.GlobDef × Expr)) :
    MetaM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) input
  let some (scalarToInt, unboxMember) := int? |
    return mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.IntSlice.of_word)
      #[quoteComparison c, program, quoteIdentifiers ids,
        ← mkEqRefl (mkConst ``NatCompareClight.FastPath.word)]
  let notMem (names : List Clight.Ident) (name : Clight.Ident) : MetaM Expr := do
    mkDecideProof (mkNot (← mkAppM ``Membership.mem
      #[← mkListLit (mkConst ``Clight.Ident) (names.map quote), quote name]))
  let slice := mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.IntSlice.mk)
    #[program, quoteIdentifiers ids, ← loweredMember input ids.scalarToInt scalarToInt,
      unboxMember,
      ← notMem [ids.first, ids.second] ids.scalarToInt, ← notMem [ids.first] ids.unbox,
      ← mkDecideProof (mkNot (← mkEq (quote ids.firstIntTemporary) (quote ids.secondIntTemporary)))]
  let int ← mkEq (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.fastPath)
    (quoteComparison c)) (mkConst ``NatCompareClight.FastPath.int)
  withLocalDeclD `int int fun int => mkLambdaFVars #[int] slice

/-- The comparisons whose `dec` wrapper, `is_scalar`, slow path and compare definitions the
lowered file of `evaluation` defines, at the identifiers of their slices, with the
membership proofs over `input`; the `Int` orders (the `int` fast path) also need the lowered
`lean_scalar_to_int` and the `lean_unbox` of the header (`unboxMember?`: the LP64 header's
external, or the inline-closure header's internal function when `inline`). -/
def contractNodes (evaluation : Evaluation) (input : Expr) (inline : Bool) :
    MetaM (List ContractNode) := do
  let mut nodes := #[]
  for (comparison, clight) in contractComparisons do
    let dec := LP64ClightContext.sourceIdentifier clight.dec
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup dec
      | continue
    let .ok ids := NatCompareClight.identifiersIn LP64ClightContext.context clight | continue
    let some isScalar := evaluation.lowered.definitions.lookup ids.isScalar | continue
    let some big := evaluation.lowered.definitions.lookup ids.big | continue
    let some compare := evaluation.lowered.definitions.lookup ids.compare | continue
    let int? ← if clight.fastPath.isInt then do
        let some scalarToInt := evaluation.lowered.definitions.lookup ids.scalarToInt
          | continue
        let some unboxMember ← unboxMember? input ids.unbox inline | continue
        pure (some (scalarToInt, unboxMember))
      else pure none
    nodes := nodes.push {
      comparison, clight, dec, function, ids
      member := ← loweredMember input dec (.function (.internal function))
      isScalarMember := ← loweredMember input ids.isScalar isScalar
      bigMember := ← loweredMember input ids.big big
      compareMember := ← loweredMember input ids.compare compare
      int := ← intSlice input comparison ids int? }
  return nodes.toList

/-- `fun c => Contract.NatComparison.casesOn c (value .eq) (value .lt) ...`, one case for each
member of `Contract.NatComparison.all`, at the type `type` of universe `level`. -/
def comparisonCases (type : Expr) (level : Level)
    (value : CompCert.V318.Concrete.Runtime.Contract.NatComparison → MetaM Expr) : MetaM Expr := do
  let comparisonType := mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison
  let motive ← withLocalDeclD `c comparisonType fun c => mkLambdaFVars #[c] type
  withLocalDeclD `c comparisonType fun c => do
    mkLambdaFVars #[c]
      (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.casesOn [level])
        (#[motive, c] ++ (← CompCert.V318.Concrete.Runtime.Contract.NatComparison.all.mapM value)))

/-- The node of `nodes` at the comparison `c`. -/
def nodeAt? (nodes : List ContractNode)
    (c : CompCert.V318.Concrete.Runtime.Contract.NatComparison) : Option ContractNode :=
  nodes.find? fun node => node.comparison.ctorIdx == c.ctorIdx

/-- The selection (`true` at the comparisons of `nodes`) and the identifiers (those of each node,
those of the first node at the other comparisons), quoted, and the proof of
`∀ c, selected c = true → c.Slice program (ids c)`: `Contract.NatComparison.Slice.mk` at each
node, with the distinct definition names `namesNodup` and the distinctness facts by `decide`,
and `Bool.false_ne_true` at the others. -/
def contractSelection (nodes : List ContractNode) (program namesNodup : Expr)
    (ofNat : Bool := false) : MetaM (Expr × Expr × Expr) := do
  let first? := nodes.head?.map (·.ids) <|> (if ofNat then
      NatCompareClight.comparisons.head?.bind fun comparison =>
        (NatCompareClight.identifiersIn LP64ClightContext.context comparison).toOption
    else none)
  let some first := first? | throwError "the lowered file defines no comparison wrapper \
    and no `lean_uintN_of_nat`, `lean_intN_of_nat` or `lean_intN_of_int` that the contract route \
    takes (`Int.decLt`, `Int.decLe`, the `ofNat` and the `ofInt` functions only under the LP64 \
    header)"
  let selected ← comparisonCases (mkConst ``Bool) 1 fun c =>
    pure (if (nodeAt? nodes c).isSome then mkConst ``Bool.true else mkConst ``Bool.false)
  let ids ← comparisonCases (mkConst ``NatCompareClight.Identifiers) 1 fun c =>
    pure (quoteIdentifiers (((nodeAt? nodes c).map (·.ids)).getD first))
  let comparisonType := mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison
  let slices ← withLocalDeclD `c comparisonType fun c => do
    let motive ← withLocalDeclD `c comparisonType fun c => do
      let chosen ← mkEq (mkApp selected c |>.headBeta) (mkConst ``Bool.true)
      mkLambdaFVars #[c] (← mkArrow chosen
        (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.Slice)
          #[c, program, (mkApp ids c).headBeta]))
    let branch (c : CompCert.V318.Concrete.Runtime.Contract.NatComparison) : MetaM Expr := do
      match nodeAt? nodes c with
      | some node =>
          let idsE := quoteIdentifiers node.ids
          withLocalDeclD `chosen (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun h => do
            mkLambdaFVars #[h] (mkAppN
              (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.Slice.mk)
              #[quoteComparison c, program, idsE, namesNodup, node.isScalarMember, node.bigMember,
                node.compareMember,
                ← mkDecideProof (mkNot (← mkEq (quote node.ids.first) (quote node.ids.second))),
                ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
                  #[← mkListLit (mkConst ``Clight.Ident)
                      [quote node.ids.first, quote node.ids.second], quote node.ids.isScalar])),
                ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
                  #[← mkListLit (mkConst ``Clight.Ident)
                      [quote node.ids.first, quote node.ids.second], quote node.ids.big])),
                ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
                  #[← mkListLit (mkConst ``Clight.Ident)
                      [quote node.ids.first, quote node.ids.second], quote node.ids.compare])),
                node.int])
      | none =>
          withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun h => do
            let slice := mkAppN
              (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.Slice)
              #[quoteComparison c, program, (mkApp ids (quoteComparison c)).headBeta]
            mkLambdaFVars #[h] (← mkAppOptM ``absurd
              #[none, slice, h, mkConst ``Bool.false_ne_true])
    mkLambdaFVars #[c]
      (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.casesOn [0])
        (#[motive, c] ++ (← CompCert.V318.Concrete.Runtime.Contract.NatComparison.all.mapM branch)))
  return (selected, ids, slices)

/-- The names whose calls are calls of the comparison of `node`: the source extern of the
comparison and every other constant with its C function (`Source.externNames` with the canonical
name `NatComparison.source node.comparison`, from the `@[extern]` attributes). -/
def ContractNode.names (node : ContractNode) : List Name :=
  Source.externNames.filter fun name =>
    Source.canonical name == CompCert.V318.Concrete.Runtime.Contract.NatComparison.source
      node.comparison

/-- The call target of `node` at the name `name` in a module over `program` whose map `functions`
maps `name` to `node.function` (`CallTarget`; the kernel checks the lookup), with the distinct
definition names `namesNodup` of the program. -/
def ContractNode.target (node : ContractNode) (name : Name) (program functions namesNodup : Expr) :
    Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
    #[program, functions, toExpr name, quote node.dec, quote node.function, lookup, node.member,
      namesNodup]

/-- The call targets of `node` at each of its names (`ContractNode.names`). -/
def ContractNode.targets (node : ContractNode) (program functions namesNodup : Expr) : List Expr :=
  node.names.map fun name => node.target name program functions namesNodup

/-! ### The `lean_uintN_of_nat` and `lean_intN_of_nat` functions

The call targets of the kinds whose `lean_uintN_of_nat` or `lean_intN_of_nat` the lowered file
defines (`ToClight.ofNatBodies`, `ToClight.intOfNatBodies`), for the same theorem: the selection
and identifiers of the `ofNat` functions of `Closing.ContractSelection`, the call targets and the
slices of the selected kinds (`Contract.OfNat.Slice`, `Contract.OfNat.IntSlice`, the field `ofNat`
of `Closing.ContractSelection.Slices`). -/

/-- A function `lean_uintN_of_nat` (`signed` false) or `lean_intN_of_nat` (`signed` true) that
the lowered file of an evaluation defines: the kind, `signed`, the identifier and Clight function,
the identifiers of the slice of the kind (`OfNatClight.identifiersOf` over the naming of
`LP64ClightContext.context`) and the membership proofs over a `Closing.Input` of the function, of
the adapted `lean_is_scalar` (the lowered file) and of the header's
`lean_unbox` (`NatComparison.UnboxMember`). -/
structure OfNatNode where
  kind : Source.ScalarKind
  signed : Bool
  symbol : Clight.Ident
  function : Clight.Function
  ids : OfNatClight.Identifiers
  member : Expr
  isScalarMember : Expr
  unboxMember : Expr

/-- The identifiers of an `ofNat` slice, quoted. -/
def quoteOfNatIdentifiers (ids : OfNatClight.Identifiers) : Expr :=
  mkAppN (mkConst ``OfNatClight.Identifiers.mk)
    #[quote ids.isScalar, quote ids.unbox, quote ids.big, quote ids.argument,
      quote ids.isScalarTemporary, quote ids.resultTemporary, quote ids.unboxTemporary,
      quote ids.bigTemporary, quote ids.intBig, quote ids.intResult]

/-- A scalar kind, quoted. -/
def quoteScalarKind : Source.ScalarKind → Expr
  | .uint8 => mkConst ``Source.ScalarKind.uint8
  | .uint16 => mkConst ``Source.ScalarKind.uint16
  | .uint32 => mkConst ``Source.ScalarKind.uint32
  | .uint64 => mkConst ``Source.ScalarKind.uint64
  | .usize => mkConst ``Source.ScalarKind.usize

/-- The functions `lean_uintN_of_nat` and `lean_intN_of_nat` that the lowered file of
`evaluation` defines with the adapted `lean_is_scalar`, by kind and then unsigned before signed,
at the identifiers of the slices of their kinds, with the membership proofs over `input`. The unbox call uses
the external or the checked body of the inline header (`unboxMember?`). -/
def ofNatNodes (evaluation : Evaluation) (input : Expr) (inline : Bool) :
    MetaM (List OfNatNode) := do
  let mut nodes := #[]
  for kind in CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds do
    for signed in [false, true] do
      let clight := CompCert.V318.Concrete.Runtime.Contract.OfNat.clightKind kind
      let symbol := LP64ClightContext.sourceIdentifier
        (if signed then clight.intSymbol else clight.symbol)
      let some (.function (.internal function)) := evaluation.lowered.definitions.lookup symbol
        | continue
      let ids := OfNatClight.identifiersOf clight
        (UIntHeaderClight.identifierOf LP64ClightContext.context)
      let some isScalar := evaluation.lowered.definitions.lookup ids.isScalar | continue
      let some unboxMember ← unboxMember? input ids.unbox inline | continue
      nodes := nodes.push {
        kind, signed, symbol, function, ids
        member := ← loweredMember input symbol (.function (.internal function))
        isScalarMember := ← loweredMember input ids.isScalar isScalar
        unboxMember }
  return nodes.toList

/-- `fun kind => Source.ScalarKind.casesOn kind (value .uint8) ... (value .usize)`, at the type
`type` of universe `level`. -/
def kindCases (type : Expr) (level : Level) (value : Source.ScalarKind → MetaM Expr) :
    MetaM Expr := do
  let kindType := mkConst ``Source.ScalarKind
  let motive ← withLocalDeclD `kind kindType fun kind => mkLambdaFVars #[kind] type
  withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind]
      (mkAppN (mkConst ``Source.ScalarKind.casesOn [level])
        (#[motive, kind] ++
          (← CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds.mapM value)))

/-- The first node of `nodes` at the kind `kind`. -/
def ofNatNodeAt? (nodes : List OfNatNode) (kind : Source.ScalarKind) : Option OfNatNode :=
  nodes.find? fun node => node.kind.ctorIdx == kind.ctorIdx

/-- The first node of `nodes` of the signedness `signed` at the kind `kind`. -/
def ofNatNodeAtSigned? (nodes : List OfNatNode) (signed : Bool) (kind : Source.ScalarKind) :
    Option OfNatNode :=
  nodes.find? fun node => node.signed == signed && node.kind.ctorIdx == kind.ctorIdx

/-- The proof of `x ∉ [ids.argument]` by `decide`, for the identifiers `ids` of an `ofNat` slice. -/
def notArgumentProof (ids : OfNatClight.Identifiers) (x : Clight.Ident) : MetaM Expr := do
  mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[← mkListLit (mkConst ``Clight.Ident) [quote ids.argument], quote x]))

/-- The proof of `x ≠ ids.intResult` by `decide`, for the identifiers `ids` of an `ofNat` slice. -/
def neIntResultProof (ids : OfNatClight.Identifiers) (x : Clight.Ident) : MetaM Expr := do
  mkDecideProof (mkNot (← mkEq (quote x) (quote ids.intResult)))

/-- The proof of `Contract.OfNat.Slice program ids` (`Contract.OfNat.Slice.mk`) from the distinct
definition names `namesNodup` of `program` and the memberships `isScalarMember` and `unboxMember`,
with the facts on the parameter by `decide` (`notArgumentProof`). -/
def ofNatSliceProof (program namesNodup : Expr) (ids : OfNatClight.Identifiers)
    (isScalarMember unboxMember : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.Slice.mk)
    #[program, quoteOfNatIdentifiers ids, namesNodup, isScalarMember, unboxMember,
      ← notArgumentProof ids ids.isScalar, ← notArgumentProof ids ids.unbox]

/-- The selection (`true` at the signedness and kind of each node of `nodes`) and the identifiers
(those of the first node at each kind, `OfNatClight.sliceIdentifiers` at the other kinds), quoted,
and the proof of `∀ signed kind, selected signed kind = true →
cond signed (Contract.OfNat.IntSlice program (ids kind)) (Contract.OfNat.Slice program (ids kind))`:
`Contract.OfNat.Slice.mk` at each unsigned node and `Contract.OfNat.IntSlice.mk` at each signed
node, with the distinct definition names `namesNodup` and the distinctness facts by `decide`, and
`Bool.false_ne_true` at the others. -/
def ofNatSelection (nodes : List OfNatNode) (program namesNodup : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let kindType := mkConst ``Source.ScalarKind
  let boolType := mkConst ``Bool
  let selectedAt (signed : Bool) : MetaM Expr := kindCases boolType 1 fun kind =>
    pure (if (ofNatNodeAtSigned? nodes signed kind).isSome then mkConst ``Bool.true
      else mkConst ``Bool.false)
  let kindToBool ← mkArrow kindType boolType
  let selected ← withLocalDeclD `signed boolType fun signed => do
    mkLambdaFVars #[signed] (mkAppN (mkConst ``Bool.casesOn [1])
      #[← mkLambdaFVars #[signed] kindToBool, signed, ← selectedAt false, ← selectedAt true])
  let ids ← kindCases (mkConst ``OfNatClight.Identifiers) 1 fun kind =>
    pure (match ofNatNodeAt? nodes kind with
      | some node => quoteOfNatIdentifiers node.ids
      | none => mkConst ``OfNatClight.sliceIdentifiers)
  let sliceType (signed kind : Expr) : Expr :=
    mkAppN (mkConst ``cond [Level.one])
      #[mkSort Level.zero, signed,
        mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.IntSlice)
          #[program, (mkApp ids kind).headBeta],
        mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.Slice)
          #[program, (mkApp ids kind).headBeta]]
  let chosenType (signed kind : Expr) : MetaM Expr :=
    mkEq (mkApp2 selected signed kind |>.headBeta) (mkConst ``Bool.true)
  let slicesAt (signed : Bool) : MetaM Expr := withLocalDeclD `kind kindType fun kind => do
    let signedE := toExpr signed
    let motive ← withLocalDeclD `kind kindType fun kind => do
      mkLambdaFVars #[kind] (← mkArrow (← chosenType signedE kind) (sliceType signedE kind))
    let branch (kind : Source.ScalarKind) : MetaM Expr := do
      match ofNatNodeAtSigned? nodes signed kind with
      | some node =>
          let slice ← ofNatSliceProof program namesNodup node.ids node.isScalarMember
            node.unboxMember
          let value ← if signed then
              pure (mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.IntSlice.mk)
                #[program, quoteOfNatIdentifiers node.ids, slice,
                  ← neIntResultProof node.ids node.ids.isScalar,
                  ← neIntResultProof node.ids node.ids.unbox,
                  ← neIntResultProof node.ids node.ids.argument])
            else pure slice
          withLocalDeclD `chosen (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun h => do
            mkLambdaFVars #[h] value
      | none =>
          withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun h => do
            mkLambdaFVars #[h] (← mkAppOptM ``absurd
              #[none, sliceType signedE (quoteScalarKind kind), h, mkConst ``Bool.false_ne_true])
    mkLambdaFVars #[kind]
      (mkAppN (mkConst ``Source.ScalarKind.casesOn [0])
        (#[motive, kind] ++
          (← CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds.mapM branch)))
  let slices ← withLocalDeclD `signed boolType fun signed => do
    let motive ← withLocalDeclD `signed boolType fun signed => do
      mkLambdaFVars #[signed] (← withLocalDeclD `kind kindType fun kind => do
        mkForallFVars #[kind] (← mkArrow (← chosenType signed kind) (sliceType signed kind)))
    mkLambdaFVars #[signed] (mkAppN (mkConst ``Bool.casesOn [0])
      #[motive, signed, ← slicesAt false, ← slicesAt true])
  return (selected, ids, slices)

/-- The names whose calls are calls of the `ofNat` extern of `node`: the extern
`Source.ScalarKind.ofNatName node.kind node.signed` and every other constant with its C function
(`Source.externNames` with that canonical name). -/
def OfNatNode.names (node : OfNatNode) : List Name :=
  Source.externNames.filter fun name => Source.canonical name == node.kind.ofNatName node.signed

/-- The call targets at each name of `names` of the function `function` at the identifier `symbol`
of the lowered file, with its membership `member`, in a module over `program` whose map
`functions` maps each name to `function` (`CallTarget`; the kernel checks each lookup), with the
distinct definition names `namesNodup` of the program. -/
def definedTargets (names : List Name) (symbol : Clight.Ident) (function : Clight.Function)
    (member program functions namesNodup : Expr) : List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote function))
  names.map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name, quote symbol, quote function, lookup, member,
        namesNodup]

/-- The call targets of `node` at each of its names in a module over `program` whose map
`functions` maps them to `node.function` (`definedTargets`). -/
def OfNatNode.targets (node : OfNatNode) (program functions namesNodup : Expr) : List Expr :=
  definedTargets node.names node.symbol node.function node.member program functions namesNodup

/-! ### The `lean_intN_of_int` functions

The call targets of the kinds whose `lean_intN_of_int` the lowered file defines
(`ToClight.ofIntBodies`), for the same theorem: the selection and identifiers of the `ofInt`
functions of `Closing.ContractSelection` with the identifier of `lean_scalar_to_int64`, the call
targets and the slices of the selected kinds (`Contract.OfNat.OfIntSlice`, the field `ofInt` of
`Closing.ContractSelection.Slices`). -/

/-- A function `lean_intN_of_int` that the lowered file of an evaluation defines: the kind, the
identifier and Clight function, the identifiers of the slice of the kind
(`OfNatClight.identifiersOf` over the naming of `LP64ClightContext.context`), the identifier of
`lean_scalar_to_int64`, and the membership proofs over a `Closing.Input` of the function, of the
adapted `lean_is_scalar` and of `lean_scalar_to_int64` (the lowered file) and of the header's
`lean_unbox` (`NatComparison.UnboxMember`). -/
structure OfIntNode where
  kind : Source.ScalarKind
  symbol : Clight.Ident
  function : Clight.Function
  ids : OfNatClight.Identifiers
  scalarToInt64 : Clight.Ident
  member : Expr
  isScalarMember : Expr
  unboxMember : Expr
  scalarToInt64Member : Expr

/-- The functions `lean_intN_of_int` that the lowered file of `evaluation` defines with the
adapted `lean_is_scalar` and `lean_scalar_to_int64`, by kind, at the identifiers of the slices of
their kinds, with the membership proofs over `input`. The call of `lean_unbox` inside
`lean_scalar_to_int64` uses the same header as the natural conversions. -/
def ofIntNodes (evaluation : Evaluation) (input : Expr) (inline : Bool) :
    MetaM (List OfIntNode) := do
  let scalarToInt64 := LP64ClightContext.sourceIdentifier NatCompareClight.scalarToInt64Name
  let some scalarToInt64Definition := evaluation.lowered.definitions.lookup scalarToInt64
    | return []
  let mut nodes := #[]
  for kind in CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds do
    let clight := CompCert.V318.Concrete.Runtime.Contract.OfNat.clightKind kind
    let symbol := LP64ClightContext.sourceIdentifier clight.ofIntSymbol
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup symbol
      | continue
    let ids := OfNatClight.identifiersOf clight
      (UIntHeaderClight.identifierOf LP64ClightContext.context)
    let some isScalar := evaluation.lowered.definitions.lookup ids.isScalar | continue
    let some unboxMember ← unboxMember? input ids.unbox inline | continue
    nodes := nodes.push {
      kind, symbol, function, ids, scalarToInt64
      member := ← loweredMember input symbol (.function (.internal function))
      isScalarMember := ← loweredMember input ids.isScalar isScalar
      unboxMember
      scalarToInt64Member := ← loweredMember input scalarToInt64 scalarToInt64Definition }
  return nodes.toList

/-- The first node of `nodes` at the kind `kind`. -/
def ofIntNodeAt? (nodes : List OfIntNode) (kind : Source.ScalarKind) : Option OfIntNode :=
  nodes.find? fun node => node.kind.ctorIdx == kind.ctorIdx

/-- The selection (`true` at the kind of each node of `nodes`), the identifiers (those of the
node at each kind, `OfNatClight.sliceIdentifiers` at the other kinds) and the identifier of
`lean_scalar_to_int64` (that of the first node, `Contract.OfNat.scalarToInt64Identifier` without
one), quoted, and the proof of `∀ kind, selected kind = true →
Contract.OfNat.OfIntSlice program (ids kind) scalarToInt64`: `Contract.OfNat.OfIntSlice.mk` at
each node, over its `Contract.OfNat.Slice` (`ofNatSliceProof`) with the distinct definition names
`namesNodup` and the distinctness facts by `decide`, and `Bool.false_ne_true` at the others. -/
def ofIntSelection (nodes : List OfIntNode) (program namesNodup : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let kindType := mkConst ``Source.ScalarKind
  let selected ← kindCases (mkConst ``Bool) 1 fun kind =>
    pure (if (ofIntNodeAt? nodes kind).isSome then mkConst ``Bool.true else mkConst ``Bool.false)
  let ids ← kindCases (mkConst ``OfNatClight.Identifiers) 1 fun kind =>
    pure (match ofIntNodeAt? nodes kind with
      | some node => quoteOfNatIdentifiers node.ids
      | none => mkConst ``OfNatClight.sliceIdentifiers)
  let scalarToInt64 := match nodes.head? with
    | some node => quote node.scalarToInt64
    | none => mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.scalarToInt64Identifier
  let sliceType (kind : Expr) : Expr :=
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.OfIntSlice)
      #[program, (mkApp ids kind).headBeta, scalarToInt64]
  let motive ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind] (← mkArrow
      (← mkEq (mkApp selected kind).headBeta (mkConst ``Bool.true)) (sliceType kind))
  let branch (kind : Source.ScalarKind) : MetaM Expr := do
    match ofIntNodeAt? nodes kind with
    | some node =>
        let slice ← ofNatSliceProof program namesNodup node.ids node.isScalarMember
          node.unboxMember
        let value := mkAppN
          (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfNat.OfIntSlice.mk)
          #[program, quoteOfNatIdentifiers node.ids, quote node.scalarToInt64, slice,
            node.scalarToInt64Member, ← notArgumentProof node.ids node.scalarToInt64,
            ← neIntResultProof node.ids node.ids.isScalar,
            ← neIntResultProof node.ids node.scalarToInt64,
            ← neIntResultProof node.ids node.ids.argument]
        withLocalDeclD `chosen (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun h => do
          mkLambdaFVars #[h] value
    | none =>
        withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``absurd
            #[none, sliceType (quoteScalarKind kind), h, mkConst ``Bool.false_ne_true])
  let slices ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind]
      (mkAppN (mkConst ``Source.ScalarKind.casesOn [0])
        (#[motive, kind] ++ (← CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds.mapM branch)))
  return (selected, ids, scalarToInt64, slices)

/-- The names whose calls are calls of the `ofInt` extern of `node`: the extern
`Source.ScalarKind.ofIntName node.kind` and every other constant with its C function
(`Source.externNames` with that canonical name). -/
def OfIntNode.names (node : OfIntNode) : List Name :=
  Source.externNames.filter fun name => Source.canonical name == node.kind.ofIntName

/-- The call targets of `node` at each of its names in a module over `program` whose map
`functions` maps them to `node.function` (`definedTargets`). -/
def OfIntNode.targets (node : OfIntNode) (program functions namesNodup : Expr) : List Expr :=
  definedTargets node.names node.symbol node.function node.member program functions namesNodup
