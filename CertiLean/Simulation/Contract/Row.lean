/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import Lean

/-!
# Contract rows

A contract row links C functions of the runtime, the registry entries (`Contract.Entry`,
Simulation/Contract.lean, which imports this module) that state their contracts, the theorem that a
model implementation meets the contracts, and the extern Lean functions whose C code reaches the
C functions. Three attributes register rows, as `@[header_row]` registers a header theorem:

* `@[contract_row "symbol" model f₁ … fₙ called_by g₁ … gₘ]` on an entry: the entry of the C
  function `symbol`, which implements the extern Lean functions `fᵢ` and which the `lean.h`
  functions of the extern Lean functions `gⱼ` call (both lists may be empty, the `called_by` part
  absent).
* `@[contract_family all model source]` on a family `entry : ι → Contract.Entry` with
  `all : List ι`: one row for the entries `all.map entry`, the C function of each member `m`
  implementing the extern Lean function `source m`; with `called_by source`, the `lean.h`
  function of `source m` calling the C function of `m` instead.
* `@[contract_family_of model called_by ops source]` on a constant `family : Contract.Family S K`
  (Simulation/Contract/Extent.lean): one row for its entries `family.entries`, whose C functions the
  `lean.h` functions of the extern Lean functions `ops.map source` call (`ops : List α`,
  `source : α → Lean.Name`, the operation table of the family); without `called_by ops`
  (`source : S → Lean.Name`), the C function of each member `m` implementing the extern Lean
  function `source m`.

`rowExtension` holds the rows of the environment. The term `contract_rows%` elaborates to the list
of their entries, and `contract_rows% [f₁, …, fₙ]` to the list of the entries of the rows that
name one of the functions `fᵢ` (as a function or a caller). The lists of entries that the call
steps read are generated this way: `Contract.registry` and `Contract.layerRegistry`
(Simulation/Contract.lean), `Contract.IntDivExact.callEntries` and
`Tactic.Certify.ArrayCall.arrayEntries`. A new contract enters such a list with one attribute line
next to its entry when the term already names its function or a caller; the functions `fᵢ` of
each term are written by hand. The other lists that name the contracts of a route are still
written by hand, one item per operation or function:

* the Clight callee of each array and string operation, with its signature
  (`Tactic.Certify.ArrayCall.callee`), and its parameter types
  (`Tactic.Certify.ArrayCall.calleeParameters`);
* the external obligations of the operations, one field each in `Runtime.ArrayCallees.Externals`
  (EndToEnd/Certify/ArrayClosing.lean);
* the contract entry of each byte array read and the list of reads, which the byte array call
  step reads (`Tactic.Certify.ByteArrayCall.entry` and `Tactic.Certify.ByteArrayCall.entries`,
  Tactic/Certify/Byte/ArrayReads.lean);
* the name lists through which `Tactic.Certify.Contract.contractCallee?`
  (Tactic/Certify/Diagnostics.lean) recognizes a call of the registry or of an `ofNat`, `ofInt` or
  `ofBitVec` extern: the comparisons of the registry (`CallResultType.contractNames`,
  Simulation/Concrete/Call/Types.lean) and `Source.Model.ofNatNames`, `Source.Model.ofIntNames`
  and `Source.Model.ofBitVecNames` (Source/Model.lean).

The attributes check that the declaration is a `Contract.Entry` (a function into `Contract.Entry`,
for a family; a `Contract.Family`, for `contract_family_of`), that the C function of the signature
(`Entry.spec`) of each entry is the row's (for a family, a string literal at each member of `all`),
that `model` is a theorem whose statement mentions the entry or the head constant of its rule
(`Entry.rule`, read both from the definition of the entry and after unfolding everything; for a
`Contract.Family`, the family or the head constant of its `Domain` or `Returns`), that each function
is implemented by its C function (its `@[extern]` name, `getExternNameFor`) and that each caller is
an extern Lean function. They do not check that the `lean.h` function of a caller calls the C
function, which is `lean.h` text: a wrong caller only adds an entry, whose contract is stated and
trusted on its own, to the lists that name the caller.

`contract_rows%` lists the entries of the rows in the order of their entry names, once each, a
family row as `all.map entry`, the row of a `Contract.Family` as `family.entries` and a run of
other rows as a list literal, so the list does not depend on the order of the imports;
`contract_rows% [f₁, …, fₙ]` does not depend on the rows of other functions that the imports
register either.
-/

@[expose] public meta section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open Lean Elab Meta

/-- The structure of the registry entries, `Contract.Entry`, by name: this module is below the one
that defines it. -/
def entryName : Name := `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Entry

/-- A contract row: the registry entry `entry`, or, for a family row (`family = some all`), the
entries `all.map entry`; the C functions `symbols` of the entries, one per entry; the theorem
`model` that a model implementation meets their rules; the extern Lean functions `functions` that
the C functions implement; and the extern Lean functions `callers` whose `lean.h` functions call
them; `familyConstant` when `entry` is a `Contract.Family`, whose entries are `family.entries`. -/
structure Row where
  symbols : Array String
  entry : Name
  family : Option Name
  model : Name
  functions : Array Name
  callers : Array Name
  familyConstant : Bool := false

/-- The contract rows registered by `@[contract_row]`, `@[contract_family]` and
`@[contract_family_of]`, in the order of registration. -/
initialize rowExtension : SimplePersistentEnvExtension Row (Array Row) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun rows => rows.foldl (· ++ ·) #[] }

/-- `@[contract_row "symbol" model f₁ … fₙ called_by g₁ … gₘ]` on a `Contract.Entry` registers it
as the contract of the C function `symbol`, met by the model implementation of the theorem
`model`, for the extern Lean functions `f₁ … fₙ` that `symbol` implements and the extern Lean
functions `g₁ … gₘ` whose `lean.h` functions call it; it rejects an entry whose signature names
another C function, a `model` that is not a theorem about the entry, a function that `symbol`
does not implement and a caller that is not an extern Lean function. -/
syntax (name := contractRow) "contract_row " str ident ident* (" called_by" ident+)? : attr

/-- `@[contract_family all model source]` on `entry : ι → Contract.Entry`, with `all : List ι` and
`source : ι → Lean.Name`, registers the entries `all.map entry` as one row: the contracts of the C
functions of their signatures, met by the model implementation of the theorem `model`, for the
extern Lean functions `source m`, each implemented by the C function of the member `m`; with
`called_by source`, the extern Lean functions `source m` whose `lean.h` functions call the C
function of `m`. It rejects the same as `contract_row`, and a signature whose C function does not
reduce to a string literal. -/
syntax (name := contractFamily) "contract_family " ident ident (" called_by")? ident : attr

/-- `@[contract_family_of model called_by ops source]` on a constant `family : Contract.Family S K`,
with `ops : List α` and `source : α → Lean.Name`, registers its entries `family.entries` as one
row: the contracts of the C functions of the signatures of the members `family.all`, met by the
model implementation of the theorem `model`, for the extern Lean functions `ops.map source` whose
`lean.h` functions call them. `@[contract_family_of model source]`, with `source : S → Lean.Name`,
registers the same row for the extern Lean functions `source m` instead, each implemented by the C
function of the member `m`. It rejects a declaration that is not a `Contract.Family`, a `model`
that is not a theorem about the family (the family, or the head constant of its `Domain` or
`Returns`), a signature whose C function does not reduce to a string literal, a caller that is
not an extern Lean function and a function that its C function does not implement. -/
syntax (name := contractFamilyOf) "contract_family_of " ident (" called_by " ident)? ident : attr

/-- The structure of the families of runtime functions, `Contract.Family`, by name. -/
def familyName : Name := `CertiLean.CompCert.V318.Concrete.Runtime.Contract.Family

/-- The constants of the statement of a model theorem that tie it to the entry `decl` (a constant,
or a function into the entries): `decl` itself and the head constant of the entry's rule at a
ghost, read from the definition of `decl` and after unfolding everything. -/
def ruleConstants (decl : Name) : MetaM (List Name) := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun parameters _ => do
    let entry := mkAppN (mkConst decl (info.levelParams.map mkLevelParam)) parameters
    let defined ← whnfCore (.proj entryName 1 ((← unfoldDefinition? entry).getD entry))
    let unfolded ← withTransparency .all <| whnf (mkApp (mkConst (entryName ++ `rule)) entry)
    let heads := [defined, unfolded].filterMap fun rule =>
      (if rule.isLambda then rule.bindingBody! else rule).getAppFn.constName?
    return decl :: heads

/-- The constants of the statement of a model theorem that tie it to the family constant `decl`
(a `Contract.Family`): `decl` itself and the head constants of its fields `Domain` and `Returns`,
read from the definition of `decl`. -/
def familyConstants (decl : Name) : MetaM (List Name) := do
  let some value := (← getConstInfo decl).value?
    | throwError "{MessageData.ofConstName decl} has no definition"
  let heads ← [3, 5].filterMapM fun field => do
    let value ← whnfCore (.proj familyName field value)
    lambdaTelescope value fun _ body => pure body.getAppFn.constName?
  return decl :: heads

/-- The C function that the signature of the entry `entry` names, by unfolding everything. -/
def symbolOf (entry : Expr) : MetaM Expr :=
  withTransparency .all <| whnf
    (mkApp (mkConst `CertiLean.EmitC.RuntimeHeaderClight.ExternalSpec.name)
      (mkApp (mkConst (entryName ++ `spec)) entry))

/-- The elements of a list that reduces to `a₁ :: … :: aₙ :: []`. -/
partial def listElements (list : Expr) : MetaM (List Expr) := do
  let list ← withTransparency .all <| whnf list
  match list.getAppFnArgs with
  | (``List.nil, #[_]) => return []
  | (``List.cons, #[_, head, tail]) => return head :: (← listElements tail)
  | _ => throwError "{list} does not reduce to a list literal"

/-- The name that a term of type `Lean.Name` reduces to. -/
partial def nameOf (name : Expr) : MetaM Name := do
  let reduced ← withTransparency .all <| whnf name
  match reduced.getAppFnArgs with
  | (``Name.anonymous, #[]) => return .anonymous
  | (``Name.num, #[pre, index]) =>
      -- Private externs carry a numeric discriminator between their module and user names.
      let some i ← withTransparency .all <| getNatValue? index
        | throwError "{name} does not reduce to a name"
      return .num (← nameOf pre) i
  | (``Name.str, #[pre, part]) =>
      let .lit (.strVal part) ← withTransparency .all <| whnf part
        | throwError "{name} does not reduce to a name"
      return .str (← nameOf pre) part
  | _ => throwError "{name} does not reduce to a name"

/-- Check a row and add it: the C functions of the entries `entries` of the declaration `decl` are
`symbols`, one per entry; `model` is a theorem tied to `decl` (`ruleConstants`); the C function of
each entry implements the extern Lean function of that entry in `functions`; each of `callers` is
an extern Lean function; `tied?`, when given, replaces `ruleConstants decl`, and
`familyConstant` marks the row of a `Contract.Family` constant. -/
def addRow (decl model : Name) (family : Option Name) (entries : List Expr) (symbols : List String)
    (functions : List (String × Name)) (callers : List Name) (tied? : Option (List Name) := none)
    (familyConstant : Bool := false) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  -- The public interface hides theorem bodies. Check the original declaration
  -- kind here so a row still requires a theorem and rejects an axiom.
  let some modelInfo := env.find? model
    | throwError "{model} is not a declaration"
  unless modelInfo matches .thmInfo _ do
    throwError "{MessageData.ofConstName model} is not a theorem"
  for (entry, symbol) in entries.zip symbols do
    let name ← symbolOf entry
    unless name == mkStrLit symbol do
      let named := match name with
        | .lit (.strVal named) => named
        | name => toString name
      throwError "the signature of {entry} names the C function {named}, not {symbol}"
  let tied ← match tied? with
    | some tied => pure tied
    | none => ruleConstants decl
  unless tied.any modelInfo.type.getUsedConstants.contains do
    throwError "the statement of {MessageData.ofConstName model} mentions neither \
      {MessageData.ofConstName decl} nor the rule of {MessageData.ofConstName decl}"
  for (symbol, function) in functions do
    unless getExternNameFor env `c function == some symbol do
      throwError "{MessageData.ofConstName function} is not implemented by the C function \
        {symbol}"
  for caller in callers do
    unless (getExternNameFor env `c caller).isSome do
      throwError "{MessageData.ofConstName caller} is not an extern Lean function"
  modifyEnv fun env => rowExtension.addEntry env
    { symbols := symbols.toArray, entry := decl, family, model,
      functions := (functions.map (·.2)).eraseDups.toArray, callers := callers.eraseDups.toArray,
      familyConstant }

initialize registerBuiltinAttribute {
  name := `contractRow
  descr := "register a contract registry entry as the contract of a C function of the runtime"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`contract_row` must be global"
    let (symbol, model, fs, gs) ← match stx with
      | `(attr| contract_row $symbol:str $model:ident $fs:ident* called_by $gs:ident*) =>
          pure (symbol, model, fs, gs)
      | `(attr| contract_row $symbol:str $model:ident $fs:ident*) => pure (symbol, model, fs, #[])
      | _ => throwUnsupportedSyntax
    let symbol := symbol.getString
    let some info := (← getEnv).findConstVal? decl
      | throwError "{decl} is not a declaration"
    unless info.type == mkConst entryName do
      throwError "{MessageData.ofConstName decl} is not a `Contract.Entry`"
    let model ← realizeGlobalConstNoOverloadWithInfo model
    let functions ← fs.mapM realizeGlobalConstNoOverloadWithInfo
    let callers ← gs.mapM realizeGlobalConstNoOverloadWithInfo
    (addRow decl model none [mkConst decl] [symbol] (functions.toList.map (symbol, ·))
      callers.toList).run' {} {} }

initialize registerBuiltinAttribute {
  name := `contractFamily
  descr := "register a family of contract registry entries as the contracts of C functions of \
    the runtime"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`contract_family` must be global"
    let (all, model, calledBy, source) ← match stx with
      | `(attr| contract_family $all:ident $model:ident called_by $source:ident) =>
          pure (all, model, true, source)
      | `(attr| contract_family $all:ident $model:ident $source:ident) =>
          pure (all, model, false, source)
      | _ => throwUnsupportedSyntax
    let all ← realizeGlobalConstNoOverloadWithInfo all
    let model ← realizeGlobalConstNoOverloadWithInfo model
    let source ← realizeGlobalConstNoOverloadWithInfo source
    (do
      let some info := (← getEnv).findConstVal? decl
        | throwError "{decl} is not a declaration"
      let .forallE _ index body _ := info.type
        | throwError "{MessageData.ofConstName decl} is not a family of `Contract.Entry`"
      unless body == mkConst entryName do
        throwError "{MessageData.ofConstName decl} is not a family of `Contract.Entry`"
      let allType ← inferType (mkConst all)
      unless ← isDefEq allType (← mkAppM ``List #[index]) do
        throwError "{MessageData.ofConstName all} is not a list of the members of \
          {MessageData.ofConstName decl}"
      unless ← isDefEq (← inferType (mkConst source)) (← mkArrow index (mkConst ``Name)) do
        throwError "{MessageData.ofConstName source} does not name a Lean function at each \
          member of {MessageData.ofConstName decl}"
      let members ← listElements (mkConst all)
      let entries := members.map (mkApp (mkConst decl))
      let symbols ← entries.mapM fun entry => do
        let .lit (.strVal symbol) ← symbolOf entry
          | throwError "the signature of {entry} names no C function literally"
        return symbol
      let sources ← members.mapM fun member => nameOf (mkApp (mkConst source) member)
      -- Some runtime externs have private Lean names. Validate each exact name
      -- in the same environment as the model and the C symbol.
      for function in sources do
        unless ((← getEnv).setExporting false).contains function do
          throwError "{function} is not a declaration"
      let (functions, callers) := if calledBy then ([], sources) else
        (symbols.zip sources, [])
      addRow decl model (some all) entries symbols functions callers).run' {} {} }

initialize registerBuiltinAttribute {
  name := `contractFamilyOf
  descr := "register the contracts of a `Contract.Family` of runtime functions"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "`contract_family_of` must be global"
    let (model, ops?, source) ← match stx with
      | `(attr| contract_family_of $model:ident called_by $ops:ident $source:ident) =>
          pure (model, some ops, source)
      | `(attr| contract_family_of $model:ident $source:ident) =>
          pure (model, none, source)
      | _ => throwUnsupportedSyntax
    let model ← realizeGlobalConstNoOverloadWithInfo model
    let ops? ← ops?.mapM realizeGlobalConstNoOverloadWithInfo
    let source ← realizeGlobalConstNoOverloadWithInfo source
    (do
      let some info := (← getEnv).findConstVal? decl
        | throwError "{decl} is not a declaration"
      let notFamily := m!"{MessageData.ofConstName decl} is not a `Contract.Family`"
      unless info.type.isAppOfArity familyName 2 && info.levelParams.isEmpty do
        throwError notFamily
      let family := mkConst decl
      let .app (.app _ members) values := info.type | throwError notFamily
      let op ← match ops? with
        | some ops => do
            let .app (.const ``List _) op ← whnf (← inferType (mkConst ops))
              | throwError "{MessageData.ofConstName ops} is not a list"
            pure op
        | none => pure members
      let elements := match ops? with
        | some ops => MessageData.ofConstName ops
        | none => m!"the members of {MessageData.ofConstName decl}"
      unless ← isDefEq (← inferType (mkConst source)) (← mkArrow op (mkConst ``Name)) do
        throwError "{MessageData.ofConstName source} does not name a Lean function at each \
          element of {elements}"
      let all ← listElements (mkApp3 (mkConst (familyName ++ `all)) members values family)
      let entries := all.map (mkApp4 (mkConst (familyName ++ `entry)) members values family)
      let symbols ← entries.mapM fun entry => do
        let .lit (.strVal symbol) ← symbolOf entry
          | throwError "the signature of {entry} names no C function literally"
        return symbol
      let (functions, callers) ← match ops? with
        | some ops => do
            let callers ← (← listElements (mkConst ops)).mapM fun op =>
              nameOf (mkApp (mkConst source) op)
            pure ([], callers)
        | none => do
            let sources ← all.mapM fun member => nameOf (mkApp (mkConst source) member)
            pure (symbols.zip sources, [])
      addRow decl model none entries symbols functions callers (some (← familyConstants decl))
        true).run' {} {} }

/-- `contract_rows%`: the list of the entries of the contract rows of the environment, in the order
of their entry names, each once, a family row as `all.map entry` and the row of a
`Contract.Family` constant as `family.entries`. Two rows of one family with different member lists
give both lists. `contract_rows% [f₁, …, fₙ]`:
the same for the rows that name one of the extern Lean functions `fᵢ` as a function or a caller;
it rejects a function that no row names. -/
syntax (name := contractRowsTerm) "contract_rows%" (" [" ident,* "]")? : term

@[term_elab contractRowsTerm]
def elabContractRows : Term.TermElab := fun stx _ => do
  let rows := rowExtension.getState (← getEnv)
  let names (row : Row) := row.functions ++ row.callers
  let selected ← match stx with
    | `(contract_rows%) => pure rows
    | `(contract_rows% [$fs,*]) => do
      let functions ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
      for function in functions do
        unless rows.any fun row => (names row).contains function do
          throwError "no contract row names {MessageData.ofConstName function}"
      pure (rows.filter fun row => (names row).any functions.contains)
    | _ => throwUnsupportedSyntax
  let key (row : Row) := s!"{row.entry} {row.family.getD .anonymous}"
  let unique := selected.foldl (init := #[]) fun unique row =>
    if unique.any (key · == key row) then unique else unique.push row
  let sorted := unique.qsort (key · < key ·)
  let entry := mkConst entryName
  sorted.foldrM (init := mkApp (mkConst ``List.nil [0]) entry) fun row list => do
    let entries ← match row.family, row.familyConstant with
      | _, true => mkAppM (familyName ++ `entries) #[mkConst row.entry]
      | some all, false => mkAppM ``List.map #[mkConst row.entry, mkConst all]
      | none, false => return mkApp3 (mkConst ``List.cons [0]) entry (mkConst row.entry) list
    if list.isAppOf ``List.nil then return entries
    mkAppM ``HAppend.hAppend #[entries, list]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
