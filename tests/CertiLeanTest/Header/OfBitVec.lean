/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Of.BitVecRoute
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Everywhere

/-!
# The `ofBitVec` conversions

`UInt8.ofBitVec`, …, `USize.ofBitVec` are the functions `lean_uintN_of_nat_mk` of `lean.h`: they
convert their argument with `lean_uintN_of_nat` and release it with `lean_dec`. The lowering of a
file that calls one defines the first two; `lean_dec` is the external function of the header.

* `mkItems`: the definitions that the lowering adds for a file that declares
  `lean_uint8_of_nat_mk`.
* `ofBits`, `roundTrip` and `inf` are certified: a parameter of type `BitVec 8`, a scalar
  signature, and a closed term whose initializer calls a conversion, as `Float.Model.inf`.
* `bitsBy` converts the result of a function that it applies, and has its claim over all worlds: the
  function map of its module, with the conversion, is one in every program that contains its C file
  (`Closing.Input.FunctionsEverywhere.withConversions`).
* At the input of `ofBits`, `Calls.ofBitVecNodes` selects `uint8` alone, and nothing without the
  `ofNat` node of the kind. The kernel accepts its program facts, its lookup in the joined function
  map and that no other kind is selected, and rejects the lookup at another function.
* `everyKind`: the premises of `RouteFunctions.ofBitVec` hold together, for all five kinds.
  `callsRefine_ofBitVec_slicesProgram`: so do those of `Contract.OfBitVec.callsRefine_ofBitVec`,
  over a unit that defines `lean_dec`.
* `roundTrip_small`: the argument of the conversion in `roundTrip` is below `2 ^ 63`, where the
  source model has a step (`Source.Model.Prim.uintOfBitVec`).
-/

namespace CertiLeanTest.Header.OfBitVec

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify.Calls

/-- A file that declares `lean_uint8_of_nat_mk`, the C function of `UInt8.ofBitVec`, and defines
no function. -/
def mkItems : List Surface.ExternalItem :=
  [.functionDeclaration
    { linkage := .external, result := .uint8, name := "lean_uint8_of_nat_mk",
      parameters := [{ type := .leanObject, name := some "a" }] }]

-- The lowering defines `lean_uint8_of_nat_mk`, the conversion `lean_uint8_of_nat` that it calls and
-- the adapted `lean_is_scalar`, and no `lean_dec`.
#guard ToClight.ofBitVecSymbols mkItems == ["lean_uint8_of_nat_mk"]
#guard (ToClight.ofNatBodies mkItems).map (·.symbol) == ["lean_uint8_of_nat"]
#guard ToClight.ofNatIsScalarNames mkItems == [NatCompareClight.isScalarName]
#guard !(ToClight.definedFunctionNames mkItems).contains "lean_dec"

-- Three definitions: the external `lean_is_scalar`, then the two functions with their bodies.
#guard match ToClight.headerDefinitions Config.lp64.context mkItems with
  | .ok definitions => definitions.map (·.2.isInternal) == [false, true, true]
  | .error _ => false

-- A unit that defines `lean_dec` itself gets the same body.
#guard ToClight.ofBitVecSymbols
    (mkItems ++ [.functionDefinition
      { linkage := .plain, result := .void, name := "lean_dec", parameters := [], body := [] }]) ==
  ["lean_uint8_of_nat_mk"]

/-- `UInt8.ofBitVec` on a bit vector: one call of `lean_uint8_of_nat_mk`. -/
def ofBits (x : BitVec 8) : UInt8 := UInt8.ofBitVec x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofBits

#assert_axioms ofBits.certified.refines ofBits.certified.total

-- The lowered file of `ofBits` repeats no declaration of the header, at both configurations.
#guard [(Config.lp64, false, ``Config.lp64),
    (Config.lp64InlineClosure, true, ``Config.lp64InlineClosure)].all fun (config, inline, name) =>
  match evaluate config ofBits.certified.record with
  | .ok evaluation =>
      (CertiLean.Tactic.Certify.globalsRejection? evaluation inline name).isNone
  | .error _ => false

/-- `UInt8.ofBitVec` of `UInt8.toBitVec`: the identity on `UInt8`, through one call of
`lean_uint8_to_nat` and one of `lean_uint8_of_nat_mk`. -/
def roundTrip (x : UInt8) : UInt8 := UInt8.ofBitVec x.toBitVec

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean roundTrip

/-- The argument of the conversion in `roundTrip` is below `smallNatBound lean64`. -/
theorem roundTrip_small (x : UInt8) :
    x.toBitVec.toNat < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by
  rw [CertiLean.Runtime.smallNatBound_lean64]
  exact Nat.lt_of_lt_of_le x.toBitVec.isLt (by decide)

set_option compiler.postponeCompile false in
/-- `Float.Model` again, a structure of this module. -/
structure MyModel where
  /-- The bit pattern. -/
  toBits : UInt64
  /-- A proof field (erased). -/
  valid : True

set_option compiler.postponeCompile false in
/-- `Float.Model.pack` again: a call of `UInt64.ofBitVec` (`lean_uint64_of_nat_mk`). -/
def MyModel.pack (f : Float.Model.UnpackedFloat) : MyModel where
  toBits := UInt64.ofBitVec (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 f)
  valid := trivial

set_option compiler.postponeCompile false in
/-- `Float.Model.inf` again: a closed term, a once cell of the lowered program. -/
def inf : MyModel := MyModel.pack (.infinity .positive)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean inf

/-- The claims of `inf` with its cell filled and with its cell empty. -/
example := And.intro @inf.certified.refines @inf.certified.refines_cold

/-- `UInt8.ofBitVec` on the result of the function `f`. -/
def bitsBy (f : UInt8 → BitVec 8) (x : UInt8) : UInt8 := UInt8.ofBitVec (f x)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere bitsBy

/-- The claim of `bitsBy` over all worlds. -/
example : ∃ need,
    bitsBy.certified.route_function.RefinesOverWorlds bitsBy.certified.input.file need :=
  ⟨_, bitsBy.certified.refines_over_worlds⟩

/-- The kernel's verdict on the theorem `type := value`, without adding it. -/
def kernel (type value : Expr) : MetaM String := do
  let declaration : Declaration :=
    .thmDecl { name := `CertiLeanTest.Header.OfBitVec.checked, levelParams := [], type, value }
  match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
  | .ok _ => return "accepted"
  | .error _ => return "rejected"

/--
info: selected: [0] [[UInt8.ofBitVec]]
---
info: without the ofNat node: 0
---
info: facts: accepted
---
info: lookup UInt8.ofBitVec: accepted
---
info: lookup at the ofNat function: rejected
---
info: unselected kinds: accepted
-/
#guard_msgs in
run_meta do
  let recording ← CertiLean.Tactic.Certify.evalRecording ``ofBits.certified.record
  let input := mkConst ``ofBits.certified.input
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | throwError "the evaluation of ofBits fails"
  let inline ← isDefEq (mkApp (mkConst ``Closing.Input.inlineClosure) input) (mkConst ``Bool.true)
  let nodes ← ofBitVecNodes evaluation input (← ofNatNodes evaluation input inline)
  logInfo m!"selected: {nodes.map (·.kind.ctorIdx)} {nodes.map (·.names)}"
  logInfo m!"without the ofNat node: {(← ofBitVecNodes evaluation input []).length}"
  let some node := nodes.head? | throwError "no node"
  let program := mkApp (mkConst ``Closing.Input.program) input
  let namesNodup ← mkAppOptM ``Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) input]
  let (selected, slices) ← ofBitVecSelection nodes input program namesNodup
  logInfo m!"facts: {← kernel (← instantiateMVars (← inferType slices)) slices}"
  let functionType := mkConst ``Clight.Function
  let empty := Expr.lam `name (mkConst ``Name) (mkApp (mkConst ``Option.none [0]) functionType)
    .default
  let lookup := mkApp (← mkAppM ``Closing.withConversions
    #[empty, selected, ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) [],
      ← CertiLean.Tactic.Certify.Once.cellsE []]) (toExpr node.kind.ofBitVecName)
  let lookupAt (function : Clight.Function) : MetaM String := do
    let value := mkApp2 (mkConst ``Option.some [0]) functionType (quote function)
    kernel (← mkEq lookup value) (← mkEqRefl value)
  logInfo m!"lookup {node.kind.ofBitVecName}: {← lookupAt node.function}"
  logInfo m!"lookup at the ofNat function: {← lookupAt node.ofNat.function}"
  -- `selected` is `false` at every kind but `uint8`.
  let others := [CertiLean.Source.ScalarKind.uint16, .uint32, .uint64, .usize].map fun kind =>
    mkApp selected (quoteScalarKind kind)
  let type ← others.foldrM (init := mkConst ``True) fun e rest => do
    mkAppM ``And #[← mkEq e (mkConst ``Bool.false), rest]
  let proof ← others.foldrM (init := mkConst ``True.intro) fun _ rest => do
    mkAppM ``And.intro #[← mkEqRefl (mkConst ``Bool.false), rest]
  logInfo m!"unselected kinds: {← kernel type proof}"

/-- A program with the functions of all five kinds and the external `lean_dec`. -/
noncomputable abbrev slicesProgram : CheckedProgram :=
  Contract.OfBitVec.mkSlicesProgram Contract.OfBitVec.externalDec

/-- **The premises of `RouteFunctions.ofBitVec` hold together**, for all five kinds, at a program with
their functions and the external `lean_dec` and at every base runtime of the counted route with the contracts of the
registry. -/
theorem everyKind (need : RouteConfig) (externs : CertiLean.Source.Model.Externs)
    (projectionIds : ProjectionHeaderClight.Identifiers) {base : MpzGhost → Runtime.Interface}
    (runtime : RouteRuntime slicesProgram base externs Contract.registry) :
    RouteFunctions need externs.on slicesProgram base projectionIds []
      (Contract.OfBitVec.ofBitVecFunctions (fun _ => true)
        (fun _ => OfNatClight.sliceIdentifiers) Contract.OfBitVec.mkIdentifiers) :=
  .ofBitVec (fun kind _ => Contract.OfBitVec.mkSlice_mkSlicesProgram (by kernel_rfl) kind)
    runtime.isScalar runtime.refCount runtime.contracts nofun

/-- There is such a base runtime. -/
example (externs : CertiLean.Source.Model.Externs) :
    ∃ base, RouteRuntime slicesProgram base externs Contract.registry :=
  ⟨_, .least Contract.registry externs _⟩

/-- **The premises of `Contract.OfBitVec.callsRefine_ofBitVec` hold together** at every kind, at
`Contract.OfBitVec.ofBitVecSlicesProgram`, whose `lean_dec` is a definition of the unit, and at the
runtime `ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost` of every base runtime and
every ghost. -/
theorem callsRefine_ofBitVec_slicesProgram (base : Runtime.Interface) (ghost : MpzGhost)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine Contract.OfBitVec.ofBitVecSlicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) ghost) projectionIds []
      (Contract.OfBitVec.ofBitVecFunctions (fun _ => true) (fun _ => OfNatClight.sliceIdentifiers)
        Contract.OfBitVec.mkIdentifiers)
      CertiLean.Source.Model.prim :=
  Contract.OfBitVec.callsRefine_ofBitVec
    (fun kind _ => Contract.OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram kind)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ ghost)
    (Contract.OfBitVec.canonical_ne_ofBitVecName fun _ member => nomatch member)

end CertiLeanTest.Header.OfBitVec
