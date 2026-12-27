/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.LCNF.Util
public import Lean.Meta.Constructions.CtorIdx

/-! The code name of a constructor index can differ from the name of its safe specification.
Recognize the two terms built by the pinned `Lean.Meta.Constructions.CtorIdx` generator. This
selects which declaration to record; it is not a proof that a C function computes its spec. -/

@[expose] public section

namespace CertiLean.Tactic.Certify

open Lean

/-- The closed, fieldless enumerations admitted by the scalar ABI. A singleton has no byte
parameter in its generated code. -/
def byteEnumeration? (env : Environment) (name : Name) : Option (List Name) := do
  let some (.inductInfo info) := env.find? name | none
  guard (info.numParams == 0 && info.numIndices == 0 && !info.isRec && info.levelParams.isEmpty &&
    2 ≤ info.ctors.length && info.ctors.length < 256 && env.contains (name.str "ctorIdx"))
  for constructor in info.ctors do
    let constant ← env.find? constructor
    guard (constant.type == mkConst name)
  return info.ctors

/-- The byte `(type.ctorIdx c).toUInt8` of a value `c` of the enumeration `type`. -/
def enumByte (type : Name) (c : Expr) : Expr :=
  mkApp (mkConst ``Nat.toUInt8) (mkApp (mkConst (Name.str type "ctorIdx")) c)

/-- The implementation selected by Lean for a constructor index. A user `implemented_by`
attribute, even with the same naming convention, does not suffice. -/
def ctorIdxImplementation? (env : Environment) (spec : Name) : Option Name := do
  let ind ← isCtorIdxCore? env spec
  guard (ind.numCtors != 1 && !Compiler.LCNF.isRuntimeBuiltinType ind.name)
  let target ← Compiler.getImplementedBy? env spec
  guard (target == spec.str "_impl" && (Compiler.getImplementedBy? env target).isNone)
  guard (!isExtern env spec && !isExtern env target)
  let some (.defnInfo safe) := env.find? spec | none
  let some (.defnInfo impl) := env.find? target | none
  guard (safe.safety == .safe && impl.safety == .unsafe && safe.levelParams == impl.levelParams &&
    safe.type == impl.type)
  let numArgs := ind.numParams + ind.numIndices
  guard (safe.value.getNumHeadLambdas == numArgs + 1 &&
    impl.value.getNumHeadLambdas == numArgs + 1)
  let args := (Array.range numArgs).map fun idx => mkBVar (numArgs - idx)
  let indType := mkAppN (mkConst ind.name (ind.levelParams.map mkLevelParam)) args
  let call := impl.value.getLambdaBody
  guard (call.getAppFn.isConstOf ``getObjTagNat && call.getAppArgs == #[indType, mkBVar 0])
  let cases := safe.value.getLambdaBody
  guard (cases.getAppFn.isConstOf (mkCasesOnName ind.name))
  let actual := cases.getAppArgs
  guard (actual.size == numArgs + 2 + ind.numCtors &&
    actual[:ind.numParams].toArray == args[:ind.numParams].toArray)
  let motive ← actual[ind.numParams]?
  guard (motive.getNumHeadLambdas == ind.numIndices + 1 && motive.getLambdaBody.isConstOf ``Nat)
  guard (actual[ind.numParams + 1:numArgs + 1].toArray == args[ind.numParams:].toArray &&
    actual[numArgs + 1]? == some (mkBVar 0))
  for ctor in ind.ctors do
    let some (.ctorInfo info) := env.find? ctor | none
    let alt ← actual[numArgs + 2 + info.cidx]?
    guard (alt.getNumHeadLambdas == info.numFields && alt.getLambdaBody == mkRawNatLit info.cidx)
  return target

/-- Name of the impure LCNF declaration that the compiler emits for `spec`. -/
def codeName (env : Environment) (spec : Name) : Name :=
  (ctorIdxImplementation? env spec).getD spec

/-- Safe spec of a recognized constructor-index implementation; otherwise the code name itself. -/
def specName (env : Environment) (code : Name) : Name :=
  match code with
  | .str spec "_impl" => if ctorIdxImplementation? env spec == some code then spec else code
  | _ => code

/-- Namespace of the certificates for the code, including its separately proved total correctness claim. -/
def certileanNamespace (env : Environment) (code : Name) : Name :=
  specName env code ++ `certified

/-- Choose the recording root in two elaborations. A redirected index must have the same
safe definition and implementation in both, not just the same implementation name. The
caller separately compares the emitted declarations and their origins. -/
def matchingCodeName (source compiled : Environment) (spec : Name) : Except String Name := do
  let code := codeName source spec
  unless code == codeName compiled spec do
    throw s!"the compilations select different implementations of {spec}"
  if code != spec then
    for name in [spec, code] do
      let some (.defnInfo left) := source.find? name | throw s!"no source definition of {name}"
      let some (.defnInfo right) := compiled.find? name | throw s!"no compiled definition of {name}"
      unless left.levelParams == right.levelParams && left.type == right.type &&
          left.value == right.value do
        throw s!"the definition of {name} differs between the compilations"
  return code

end CertiLean.Tactic.Certify
