/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.Total

/-!
# The statements of `returns`

What `certifyDeclaration` needs to state the return theorem `f.certified.returns` of a scalar
body: the binder type of each scalar row (`ScalarRow.binderType`), the scalar a literal
denotes (`literalScalar?`), the ways through the `cases` blocks of a body with the scalar each
returns (`ReturnPath`, `resultsOf`), the constructor counts and the `Option UInt32` shape of the
parameters (`constructorCounts`, `optionParameter`), and the binder names of the statement
(`binderNameOf`). `Tactic.Certify.Verdict` builds the statement from these.
`returnsAtCallsTheorem?` states `f.certified.returnsAtCalls`, `EndToEnd.ReturnsAtCalls` from a scalar
`f.certified.total` (scalar arguments, a scalar result or a result tagged as `lean_box(n)`), and
`returnsValueTheorem?` states `f.certified.returnsValue`, `EndToEnd.Returns` of the Lean definition
applied, from a scalar `f.certified.total` at every runtime interface (both
read the total with `scalarTotal?`, and each is one application of a lemma for every program).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The type of the variable a parameter of a row takes in the statement of `returns`: the word of
its scalar, for a floating-point row the word of the bits. -/
def _root_.CertiLean.EndToEnd.ScalarRow.binderType : ScalarRow → Expr
  | .uint8 => mkConst ``UInt8
  | .uint16 => mkConst ``UInt16
  | .uint32 | .float32 => mkConst ``UInt32
  | .uint64 | .usize | .float => mkConst ``UInt64

/-- The `Runtime.Scalar` a scalar literal denotes, as a numeral, or `none`. -/
def literalScalar? : LetValue .impure → MetaM (Option Expr)
  | .lit literal =>
      match literalRow? literal, literal with
      | some row, .uint8 value => scalar row value.toNat
      | some row, .uint16 value => scalar row value.toNat
      | some row, .uint32 value => scalar row value.toNat
      | some row, .uint64 value => scalar row value.toNat
      | some row, .usize value => scalar row value.toNat
      | _, _ => pure none
  | _ => pure none
where
  scalar (row : ScalarRow) (value : Nat) : MetaM (Option Expr) := do
    return some (mkApp (mkConst row.scalarConstructor) (← mkNumeral row.binderType value))

/--
A way through the `cases` blocks of a body: the tags of the parameters its
`cases` blocks examine, and the scalar it returns in terms of the variables of
the parameters.
-/
structure ReturnPath where
  /-- The parameters the `cases` blocks on the way examine, with the tag each takes. -/
  fixed : List (FVarId × Nat)
  /-- The scalar the way returns. -/
  result : Expr

/-- Whether `f` is a constant of the environment with one parameter, of type `Option UInt32`. -/
def optionParameter (f : Name) : MetaM Bool := do
  let some info := (← getEnv).find? f | return false
  forallTelescope info.type fun variables _ => do
    let #[x] := variables | return false
    isDefEq (← inferType x) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``UInt32))

/--
For each parameter of `f` in order, the number of constructors of its type
when that is an inductive type, or `none`; `[]` when `f` is not a constant of
the environment.
-/
def constructorCounts (f : Name) : MetaM (List (Option Nat)) := do
  let some info := (← getEnv).find? f | return []
  forallTelescope info.type fun variables _ => variables.toList.mapM fun x => do
    match (← whnf (← inferType x)).getAppFn with
    | .const name _ =>
        match (← getEnv).find? name with
        | some (.inductInfo info) => return some info.ctors.length
        | _ => return none
    | _ => return none

/--
The ways through the body that `run` follows when each variable of `values`
holds its scalar, each variable of `tagged` holds the tagged value with its
payload, a parameter with the tag `tag` holds a constructor object whose object
fields are the tagged values with the payloads `fields` gives the parameter and
`tag`, and each parameter of `parameters` that a `cases` block examines holds,
in increasing order, the tag of an alternative of the block or, when the block
has a default alternative, each tag below the number of constructors that
`counts` gives the parameter's source type: for each, the tags fixed and the
scalar returned. A `let` is a scalar literal, an `oproj` of such a field of a
parameter whose tag is fixed, or an `unbox` of type `UInt32` of a variable of
`tagged`. `none` when some way has another `let`, returns no scalar that
`values` gives, or a `cases` block examines a variable that is not a parameter,
or `counts` gives no number for a parameter a block with a default alternative
examines.
-/
partial def resultsOf (parameters : List FVarId) (counts : List (FVarId × Nat))
    (fields : List ((FVarId × Nat) × List Expr)) (tagged : List (FVarId × Expr))
    (values : List (FVarId × Expr)) (fixed : List (FVarId × Nat)) :
    Code .impure → MetaM (Option (List ReturnPath))
  | .return fvarId => pure <| (values.lookup fvarId).map fun result => [{ fixed, result }]
  | .let declaration next => do
      match declaration.value with
      | .oproj index object =>
          let payload? := do
            let tag ← fixed.lookup object
            let payloads ← fields.lookup (object, tag)
            payloads[index]?
          match payload? with
          | some payload =>
              resultsOf parameters counts fields ((declaration.fvarId, payload) :: tagged)
                values fixed next
          | none => pure none
      | .unbox boxed =>
          match ScalarRow.ofImpureType? declaration.type, tagged.lookup boxed with
          | some .uint32, some payload =>
              let value := mkApp (mkConst ``CertiLean.Runtime.Scalar.uint32)
                (mkApp (mkConst ``Nat.toUInt32) payload)
              resultsOf parameters counts fields tagged ((declaration.fvarId, value) :: values)
                fixed next
          | _, _ => pure none
      | _ =>
          match ← literalScalar? declaration.value with
          | some value =>
              resultsOf parameters counts fields tagged ((declaration.fvarId, value) :: values)
                fixed next
          | none => pure none
  | .cases cases => do
      unless parameters.contains cases.discr do return none
      let alternatives := cases.alts.toList
      let explicit := alternatives.filterMap fun
        | .ctorAlt info _ _ => some info.cidx
        | _ => none
      let tags? ← match fixed.lookup cases.discr with
        | some tag => pure (some [tag])
        | none =>
            if alternatives.any (· matches .default _) then
              pure ((counts.lookup cases.discr).map List.range)
            else pure (some (explicit.toArray.qsort (· < ·)).toList)
      let some tags := tags? | return none
      let mut paths := #[]
      for tag in tags do
        let arm? := (alternatives.findSome? fun
            | .ctorAlt info code _ => if info.cidx = tag then some code else none
            | _ => none) <|> (alternatives.findSome? fun
            | .default code => some code
            | _ => none)
        if let some arm := arm? then
          let fixed := if (fixed.lookup cases.discr).isSome then fixed
            else fixed ++ [(cases.discr, tag)]
          let some armPaths ← resultsOf parameters counts fields tagged values fixed arm
            | return none
          paths := paths ++ armPaths.toArray
      return some paths.toList
  | _ => pure none

/-- The name a parameter's variable takes in the statement of `returns`. -/
def binderNameOf (parameter : Param .impure) : Name :=
  let rec strip : Name → Name
    | .num pre _ => strip pre
    | name => name
  match strip parameter.binderName.eraseMacroScopes with
  | .anonymous => `x
  | name => name


/-- The scalars `E` of `fun a => List.map scalarValue E` and the scalar `R` of
`fun b => scalarValue R`: the body of a lambda that applies `scalarValue` (to each element of a
list when `list`), with its binder name and type. A list of `scalarValue s` and `Value.long w`, as the
call route states the arguments beside an erased one (`Calls.erasedArgument`), has the scalars `s`
and `.uint64 w`: the two forms are equal by definition. -/
def scalarValueBody? (list : Bool) : Expr → Option (Name × Expr × Expr)
  | .lam name type body _ =>
    if list then
      if body.isAppOfArity ``List.map 4 && body.appFn!.appArg!.isConstOf ``scalarValue then
        some (name, type, body.appArg!)
      else do
        let scalar := mkConst ``CertiLean.Runtime.Scalar
        let scalars ← (← body.listLit?).2.mapM scalar?
        some (name, type, scalars.foldr (mkApp3 (mkConst ``List.cons [0]) scalar)
          (mkApp (mkConst ``List.nil [0]) scalar))
    else (scalar? body).map (name, type, ·)
  | _ => none
where
  /-- The scalar `R` of the value `scalarValue R`, and `.uint64 w` of `Value.long w`. -/
  scalar? (value : Expr) : Option Expr :=
    if value.isAppOfArity ``scalarValue 1 then some value.appArg!
    else if value.isAppOfArity ``CompCert.V318.Concrete.Value.long 1 then
      some (mkApp (mkConst ``CertiLean.Runtime.Scalar.uint64) value.appArg!)
    else none

/--
The binder `base` of a total stated at `GeneratedRuntime base program ids` for every `base`, with
`program`, `ids` and its index among `binders`, when no other binder mentions `base`; `none` for
another runtime interface.
-/
def generatedBase? (binders : Array Expr) (runtime : Expr) :
    MetaM (Option (Expr × Expr × Expr × Nat)) := do
  unless runtime.isAppOfArity ``CompCert.V318.Concrete.Runtime.GeneratedRuntime 3 do return none
  let args := runtime.getAppArgs
  let base := args[0]!
  let some index := binders.findIdx? (· == base) | return none
  for binder in binders do
    if binder != base && (← inferType binder).containsFVar base.fvarId! then return none
  return some (base, args[1]!, args[2]!, index)

/-- How the outputs of a scalar total relate the result `b` to its scalar `R[b]`. -/
inductive ScalarOutputs where
  /-- `clightOutputs program runtime (fun b => scalarValue R[b]) inj`. -/
  | scalar (inj : Expr)
  /-- `clightValueOutputs program runtime rep distinguishes`, a tagged result: `rep` is
  `MemRep.nat.holds memory` (a `Nat` result, `R[n] = .uint64 (taggedWord n)`) or
  `fun b => MemRep.nat.holds memory I[b]` (`R[b] = .uint64 (taggedWord I[b])`), and `value` the
  proof `∀ b v, rep b v → v = scalarValue R[b]` from `MemRep.nat_value memory`. -/
  | value (rep distinguishes value : Expr)

/-- A theorem `f.certified.total` in the form that certify states for scalar arguments and a scalar
or tagged result, under its binders `binders` (`scalarTotal?`): `TotalCorrect (clightSystem
program runtime function) (clightCallInputs program runtime args) outputs f` with
`args = fun a => List.map scalarValue E[a]` and the outputs `ScalarOutputs`. -/
structure ScalarTotal where
  /-- The constant `f.certified.total` at its level parameters. -/
  total : Expr
  /-- The binders of the statement (a runtime interface, the `base` of `GeneratedRuntime`, or
  none). -/
  binders : Array Expr
  /-- The checked program. -/
  program : Expr
  /-- The runtime interface of the statement. -/
  runtime : Expr
  /-- The Clight function. -/
  function : Expr
  /-- The type `A` of the Lean arguments (a right-nested tuple). -/
  inputType : Expr
  /-- The type `B` of the Lean result. -/
  outputType : Expr
  /-- `fun a => List.map scalarValue E[a]`. -/
  args : Expr
  /-- `fun a => E[a]`, the scalars of the arguments. -/
  encode : Expr
  /-- `fun b => R[b]`, the scalar of the result. -/
  resultOf : Expr
  /-- The outputs. -/
  outputs : ScalarOutputs
  /-- The Lean function. -/
  f : Expr

/-- The lemma that turns the total of `t` into a return, `scalar` for `.scalar` outputs or `tagged`
for `.value` outputs, with its arguments from `enc` to `f`: `enc res inj f`, or
`enc res Rep distinguishes f` and the `value` premise. -/
def ScalarTotal.returnLemma (t : ScalarTotal) (scalar tagged : Name) : Name × Array Expr :=
  match t.outputs with
  | .scalar inj => (scalar, #[t.encode, t.resultOf, inj, t.f])
  | .value rep distinguishes value =>
    (tagged, #[t.encode, t.resultOf, rep, distinguishes, t.f, value])

/-- `k` on the statement of the theorem `total` in the scalar form (`ScalarTotal`), inside the
telescope of its binders; `none` for another form (inputs built in memory or a result read from the
memory). -/
def scalarTotal? {α : Type} (total : Name) (k : ScalarTotal → MetaM (Option α)) :
    MetaM (Option α) := do
  let info ← getConstInfo total
  let levels := info.levelParams.map Level.param
  forallTelescope info.type fun binders body => do
    unless body.getAppFn.isConstOf ``Source.Claim.TotalCorrect && body.getAppNumArgs ≥ 4 do
      return none
    let args := body.getAppArgs
    let system := args[args.size - 4]!
    let inputs := args[args.size - 3]!
    let outputs := args[args.size - 2]!
    unless system.isAppOfArity ``Source.Claim.clightSystem 3 &&
        inputs.isAppOfArity ``Source.Claim.clightCallInputs 4 do return none
    let systemArgs := system.getAppArgs
    let some (argumentName, inputType, scalars) := scalarValueBody? true inputs.appArg!
      | return none
    let some (outputType, resultOf, outputs') ← resultOf? outputs | return none
    k { total := mkConst total levels, binders, program := systemArgs[0]!,
        runtime := systemArgs[1]!, function := systemArgs[2]!, inputType, outputType,
        args := inputs.appArg!, encode := .lam argumentName inputType scalars .default,
        resultOf, outputs := outputs', f := args[args.size - 1]! }
where
  /-- The result type, `fun b => R[b]` and the `ScalarOutputs` of the outputs. -/
  resultOf? (outputs : Expr) : MetaM (Option (Expr × Expr × ScalarOutputs)) := do
    if outputs.isAppOfArity ``Source.Claim.clightOutputs 5 then
      let some (name, type, result) := scalarValueBody? false outputs.appFn!.appArg!
        | return none
      return some (type, .lam name type result .default, .scalar outputs.appArg!)
    unless outputs.isAppOfArity ``Source.Claim.clightValueOutputs 5 do return none
    let rep := outputs.appFn!.appArg!
    let tagged (index : Expr) := mkApp (mkConst ``CertiLean.Runtime.Scalar.uint64)
      (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) index)
    let natValue (memory index : Expr) :=
      mkApp2 (mkConst ``Source.Claim.MemRep.nat_value) memory index
    let isNat (holds : Expr) (arity : Nat) :=
      holds.isAppOfArity ``Source.Claim.MemRep.holds arity &&
        (holds.getArg! 1).isConstOf ``Source.Claim.MemRep.nat
    if isNat rep 3 then
      let nat := mkConst ``Nat
      return some (nat, .lam `n nat (tagged (.bvar 0)) .default,
        .value rep outputs.appArg! (mkApp (mkConst ``Source.Claim.MemRep.nat_value) rep.appArg!))
    let .lam name type body _ := rep | return none
    unless isNat body 4 && !(body.getArg! 2).hasLooseBVars do return none
    let memory := body.getArg! 2
    let index := body.getArg! 3
    return some (type, .lam name type (tagged index) .default,
      .value rep outputs.appArg! (.lam name type (natValue memory index) .default))

/--
The statement and proof of `f.certified.returnsAtCalls` from the theorem `total`, `f.certified.total`,
when its statement has the scalar form (`scalarTotal?`) under its binders `ρ …`. The statement is
`∀ ρ … a, ReturnsAtCalls program runtime function E[a] R[f a]`, the proof
`EndToEnd.ReturnsAtCalls.of_totalCorrect` (scalar result) or `EndToEnd.ReturnsAtCalls.of_totalValue`
(tagged result, `R[b] = .uint64 (taggedWord I[b])`) on `total ρ …` at `a`, for every program and
runtime interface. At `runtime = GeneratedRuntime base program' ids` for every `base` that no
other binder mentions (`generatedBase?`), the statement is at every runtime `base` that meets the
helper contracts at every external function instead: `∀ base (includes : GeneratedRuntime.IncludesOn
(fun _ => True) base program' ids) … a, ReturnsAtCalls program base function E[a] R[f a]`, by
`EndToEnd.ReturnsAtCalls.of_generatedRuntime` (the two statements are equivalent,
`GeneratedRuntime.IncludesOn.generatedRuntime`). `none` for
another form.
-/
def returnsAtCallsTheorem? (total : Name) : MetaM (Option (Expr × Expr)) :=
  scalarTotal? total fun t => do
    -- the statement over the binders `outer` at the runtime interface `runtime'`, the proof the
    -- image under `transport` of the proof at `t.runtime`
    let state (outer : Array Expr) (runtime' : Expr) (transport : Expr → Expr → Expr → Expr) :
        MetaM (Option (Expr × Expr)) :=
      withLocalDeclD `a t.inputType fun a => do
        let scalarsA := t.encode.beta #[a]
        let resultA := t.resultOf.beta #[(mkApp t.f a).headBeta]
        let type := mkAppN (mkConst ``ReturnsAtCalls)
          #[t.program, runtime', t.function, scalarsA, resultA]
        let (lemma, args) :=
          t.returnLemma ``ReturnsAtCalls.of_totalCorrect ``ReturnsAtCalls.of_totalValue
        let value := mkAppN (mkConst lemma)
          (#[t.inputType, t.outputType, t.program, t.runtime, t.function] ++ args ++
            #[mkAppN t.total t.binders, a])
        let all := outer.push a
        return some (← mkForallFVars all type,
          ← mkLambdaFVars all (transport scalarsA resultA value))
    match ← generatedBase? t.binders t.runtime with
    | some (base, generated, ids, index) =>
      let includesType :=
        mkApp4 (mkConst ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.IncludesOn)
          (.lam `_ (mkConst ``CompCert.V318.Clight.ExternalFunction) (mkConst ``True) .default)
          base generated ids
      withLocalDeclD `includes includesType fun includes =>
        state ((t.binders.extract 0 (index + 1)).push includes ++
            t.binders.extract (index + 1) t.binders.size) base
          fun scalarsA resultA returns =>
            mkAppN (mkConst ``ReturnsAtCalls.of_generatedRuntime)
              #[t.program, generated, base, ids, includes, t.function, scalarsA, resultA,
                returns]
    | none => state t.binders t.runtime fun _ _ returns => returns

/--
The statement and proof of `f.certified.returnsValue` from the theorem `total`, `f.certified.total`,
when its statement has the scalar form (`scalarTotal?`) at every runtime interface (its last binder
is the runtime interface, after the erased parameters `ρ …` of `f`):
`∀ ρ … a, Returns program function E[a] R[f a]`. The call on the scalars of
the Lean arguments `a` returns the scalar of the Lean definition applied, `R[f a]`, at every
runtime interface: the proof is `EndToEnd.Returns.of_forall_totalCorrect` (scalar result) or
`EndToEnd.Returns.of_forall_totalValue` (tagged result) on `total`, for every program.
Whatever scalar the call returns otherwise (for example the one of a conjunct of
`f.certified.returns`, the result of the LCNF interpreter) is that one
(`EndToEnd.Returns.of_totalCorrect`). `none` for another form or a total at fewer runtime
interfaces.
-/
def returnsValueTheorem? (total : Name) : MetaM (Option (Expr × Expr)) :=
  scalarTotal? total fun t => do
    unless t.binders.back? == some t.runtime do return none
    let erased := t.binders.pop
    let (lemma, args) :=
      t.returnLemma ``Returns.of_forall_totalCorrect ``Returns.of_forall_totalValue
    let closed := #[t.program, t.function, t.args] ++ args
    if closed.any (·.containsFVar t.runtime.fvarId!) then return none
    withLocalDeclD `a t.inputType fun a => do
      let scalarsA := t.encode.beta #[a]
      let resultA := t.resultOf.beta #[(mkApp t.f a).headBeta]
      let type := mkAppN (mkConst ``Returns) #[t.program, t.function, scalarsA, resultA]
      let value := mkAppN (mkConst lemma)
        (#[t.inputType, t.outputType, t.program, t.function] ++ args ++
          #[mkAppN t.total erased, a])
      let binders := erased.push a
      return some (← mkForallFVars binders type, ← mkLambdaFVars binders value)

end CertiLean.Tactic.Certify
