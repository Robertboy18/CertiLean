/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Certify
public import CertiLeanCertify.Context

/-!
# The header and extern checks of `lake exe certify`

The parts of `lake exe certify` (`CertiLeanCertify.Main`) about the `@[extern]` functions of a
module and the functions of `lean.h` its C calls:

* `headerText` records where a runtime operation comes from.
* `natCompareExterns` and `ofNatExterns`: the external C functions that the bodies of the
  comparison wrappers and of the `ofNat`, `ofInt`, `Int` arithmetic and `toInt` conversions that the
  lowered C file defines call, as the report prints them;
* `externDisagreement`, `copyDisagreement` and `headerVerdict?`: the verdict of the header route
  (`headerRoute?`) for an `@[extern]` function of the module, decided in the certifying environment,
  with the rejections when the certifying environment's copy is not the module's function or binds
  another C function;
* `implementationOf` and `implementationCallees`: the external C functions and the functions of
  other modules that a function's code calls, through `@[implemented_by]`;
* `recordedCallees` and `joinCallees`: the same for the C file of a recording, and for two files
  together;
* `tableSymbols`: the symbols of the functions of `lean.h` whose table bodies a lowered unit
  defines.

These are programs of the binary, not theorems: nothing here is proved.
-/

public meta section

open Lean Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

namespace CertiLeanCertify

/-- The source of an external operation. The runtime counters use a
C++ standard-library function and an MPZ method. The model adapts
lean_is_scalar and treats the other header functions as declared. -/
def headerText (symbol : String) : String :=
  let origin :=
    if symbol == CertiLean.EmitC.NatCompareClight.isScalarName then "lean.h, adapted"
    else if symbol == CertiLean.Tactic.Header.Inline.TrailingZeros.library.spec.name then
      "C++ standard library, runtime/object.cpp:1733"
    else if symbol == CertiLean.Tactic.Header.Inline.TrailingZeros.mpz.spec.name then
      "runtime/mpz.h:301, runtime/mpz.cpp:259–262 or 918–923"
    else if symbol == CertiLean.Tactic.Header.Inline.TrailingZeros.allocate.spec.name then
      "lean.h:1706, runtime/object.cpp:1425–1431"
    else "lean.h"
  s!"{symbol} ({origin})"

/--
The external C functions that the bodies of the comparison wrappers `decs` call
(`EmitC.NatCompareClight.definitionsIn`), as the report prints them: the adapted
`lean_is_scalar`, then `lean_unbox` when a wrapper is an `Int` order (`lean_scalar_to_int`
calls it), then the slow path of each (`Comparison.big`, such as `lean_int_big_eq`).
-/
def natCompareExterns (decs : Array String) : Array String :=
  let selected := CertiLean.EmitC.NatCompareClight.comparisons.filter (decs.contains ·.dec)
  if selected.isEmpty then #[]
  else (headerText CertiLean.EmitC.NatCompareClight.isScalarName ::
    ((if selected.any (·.fastPath.isInt) then
        [s!"{CertiLean.EmitC.NatCompareClight.unboxName} (lean.h)"]
      else []) ++
      selected.map fun comparison => s!"{comparison.big} (lean.h)")).toArray

/--
The external C functions that the bodies of the `ofNat` and `ofInt` conversions `symbols`
(`EmitC.OfNatClight.definition`, `EmitC.OfNatClight.intDefinition`,
`EmitC.OfNatClight.ofIntDefinition`, whose `lean_scalar_to_int64` calls `lean_unbox`) call, as the
report prints them: the adapted `lean_is_scalar`, `lean_unbox`, then the slow path of each unsigned
conversion (`OfNatClight.Kind.bigSymbol`, such as `lean_uint8_of_big_nat`), then that of each kind
with a signed one (`OfNatClight.Kind.intBigSymbol`, such as `lean_int8_of_big_int`, the slow path
of both `lean_int8_of_nat` and `lean_int8_of_int`), then for `lean_nat_to_int`
(`EmitC.NatToIntClight.clight1NatToIntFunction`) its big path `lean_big_size_t_to_int`, then for
the `Int` arithmetic (`EmitC.IntArithClight.Kind`, whose `lean_scalar_to_int64` and, for the
quotients, `lean_scalar_to_int` call `lean_unbox`) the big path of each (`Kind.bigName`, such as
`lean_int_big_add` or `lean_int_big_div`), and for the `Int`
arithmetic or the signed conversions `lean_int8_to_int` to `lean_isize_to_int`
(`EmitC.IntArithClight.ToInt`) the big path `lean_big_int64_to_int` of their `lean_int64_to_int`.
-/
def ofNatExterns (symbols : Array String) : Array String :=
  let unsigned := CertiLean.EmitC.OfNatClight.Kind.all.filter (symbols.contains ·.symbol)
  let signed := CertiLean.EmitC.OfNatClight.Kind.all.filter fun kind =>
    symbols.contains kind.intSymbol || symbols.contains kind.ofIntSymbol
  let natToInt := symbols.contains CertiLean.EmitC.NatToIntClight.symbol
  let intArith := CertiLean.EmitC.IntArithClight.Kind.all.filter (symbols.contains ·.symbol)
  let toInt := CertiLean.EmitC.IntArithClight.ToInt.all.filter (symbols.contains ·.symbol)
  if unsigned.isEmpty && signed.isEmpty && !natToInt && intArith.isEmpty && toInt.isEmpty then #[]
  else (headerText CertiLean.EmitC.NatCompareClight.isScalarName ::
    s!"{CertiLean.EmitC.NatCompareClight.unboxName} (lean.h)" ::
      (unsigned.map fun kind => s!"{kind.bigSymbol} (lean.h)") ++
      (signed.map fun kind => s!"{kind.intBigSymbol} (lean.h)") ++
      (if natToInt then [s!"{CertiLean.EmitC.NatToIntClight.bigName} (lean.h)"] else []) ++
      (intArith.map fun kind => s!"{kind.bigName} (lean.h)") ++
      (if intArith.isEmpty && toInt.isEmpty then []
        else [s!"{CertiLean.EmitC.IntArithClight.bigInt64ToIntName} (lean.h)"])).toArray

/-- The reason for an `@[extern]` function `f` whose module binds it to the C function `symbol`
while the certifying environment's copy of `f` has another `@[extern]` attribute, with the C
function `other` when it names one: no header row of the certifying environment is about the
module's binding. -/
def externDisagreement (f : Name) (symbol : String) (other : Option String) : String :=
  let theirs := match other with
    | some other => s!"the C function {other}"
    | none => "no C function"
  s!"extern: the module implements {f} by the C function {symbol}, the certifying environment's \
    copy of {f} has another `@[extern]` attribute, with {theirs}; no header row is about the \
    module's C function"

/-- The reason for an `@[extern]` function `f` of the module with the C function `symbol` when the
certifying environment has another function under the name `f`, by `why` (`originDisagreement`): a
header row is about that one. -/
def copyDisagreement (f : Name) (symbol why : String) : String :=
  s!"extern: implemented by the C function {symbol}; no header row is about the module's {f}: {why}"

/-- The verdict of the header route (`headerRoute?`) for `name`, an `@[extern]` function of the
module with a C function and without `@[implemented_by]`, decided in the certifying environment,
which has the header table (the module's environment has it only when the module imports it);
`none` for any other function. When the certifying environment does not have `name`, or has it as a
copy without its `@[extern]` attribute (the copy of a constant of the module that an earlier
function uses), the table has no row of the module's `name`, which is rejected in R with
`noRowReason`. When it has `name`, the row is about the module's function only if the two are the
same declaration and so are the constants that they use, up to the names of auxiliary definitions
and theorems, which another elaboration of the module numbers otherwise (`originDisagreement`, the
comparison for every other constant that a certificate names); a disagreement is rejected in R
(`copyDisagreement`). When the certifying environment's copy has an `@[extern]` attribute other than
the module's (`externDisagreement`), the row it selects is about a C function other than the one the
module's code calls, which is rejected in R as well. -/
def headerVerdict? (context : Context) (moduleEnv : Environment) (certifying : Option Environment)
    (name : Name) : IO (Option (Verdict × Option Environment)) := do
  let some symbol := getExternNameFor moduleEnv `c name | return none
  if (Compiler.getImplementedBy? moduleEnv name).isSome then return none
  let some env := certifying | return none
  unless env.contains name do
    return some (.rejected { phase := "R (record)", reason := noRowReason name symbol }, certifying)
  if let .error (_, why) := originDisagreement moduleEnv env (fun _ => false) [name] {} then
    let reason := copyDisagreement name symbol why
    return some (.rejected { phase := "R (record)", reason }, certifying)
  if let some data := getExternAttrData? env name then
    unless some data == getExternAttrData? moduleEnv name do
      let reason := externDisagreement name symbol (getExternNameFor env `c name)
      return some (.rejected { phase := "R (record)", reason }, certifying)
  let (result, env) ← context.run env (headerRoute? name).run
  return match result with
    | .ok (some certified) => some (.certified certified, some env)
    -- a copy of the module's `name` without its `@[extern]` attribute: no row is about it
    | .ok none =>
        some (.rejected { phase := "R (record)", reason := noRowReason name symbol }, some env)
    | .error rejection => some (.rejected rejection, some env)

/--
The end of the chain of `@[implemented_by]` attributes from `name` in `env`: `name` when it has
none, followed while the chain does not come back to a constant already on it.
-/
partial def implementationOf (env : Environment) (name : Name) (visited : NameSet := {}) : Name :=
  match Compiler.getImplementedBy? env name with
  | some next => if visited.contains next || next == name then name
      else implementationOf env next (visited.insert name)
  | none => name

/--
The external C functions and the functions of other modules that the code of the function `f`
of the module calls, as `calleesOf` gives them, through `@[implemented_by]`: Lean's compiler
compiles the implementation instead of `f` (`implementationOf`), so `f` has no impure LCNF
declaration. An external implementation is the external C function; an implementation of
another module, whose body is not followed, is a call into that module; for one of the module,
`calleesOf` of the implementation. A function without `@[implemented_by]` gets `calleesOf f`.
-/
def implementationCallees (f : Name) :
    CoreM (Array (Name × Option String) × Array Name × Except String HeaderCalls) := do
  let env ← getEnv
  let target := implementationOf env f
  if target == f then return ← calleesOf f
  if isExtern env target then return (#[(target, getExternNameFor env `c target)], #[], .ok {})
  if (env.getModuleIdxFor? target).isSome then return (#[], #[target], .ok {})
  calleesOf target

/--
What the C file of `recording` calls, a recording of the code of `f`: `implementationCallees f` when
the compiled bodies of the module are those of the recording alone. The environment is that of the
module, with the functions of other modules that certify linked. A linked function has its body in
the recording, so it is not among the functions of other modules. The initializer of a closed term
that the recording leaves out (`Recording.isCut`) has none, so what only it calls is in no list, and
neither is the closed term, which is no function of another module.
-/
def recordedCallees (f : Name) (recording : Recording) :
    CoreM (Array (Name × Option String) × Array Name × Except String HeaderCalls) := do
  let env ← getEnv
  let recorded := Compiler.LCNF.impureExt.modifyState env fun _ =>
    recording.localDeclarations.foldl (fun bodies body => bodies.insert body.name body) {}
  let (externs, others, header) ← withEnv recorded (implementationCallees f)
  return (externs, others.filter (!isClosedTermName env ·), header)

/-- The elements of the arrays, each once, in their first order. -/
def union {α : Type} [BEq α] (arrays : Array (Array α)) : Array α :=
  arrays.foldl (init := #[]) fun acc array =>
    array.foldl (init := acc) fun acc x => if acc.contains x then acc else acc.push x

/--
The calls of two C files together, each as `implementationCallees` gives them. A function of
`lean.h` that the function section of one of them calls is not among those that only a module
initializer calls.
-/
def joinCallees
    (one two : Array (Name × Option String) × Array Name × Except String HeaderCalls) :
    Array (Name × Option String) × Array Name × Except String HeaderCalls :=
  (union #[one.1, two.1], union #[one.2.1, two.2.1], do
    let first ← one.2.2
    let second ← two.2.2
    let both (part : HeaderCalls → Array String) := union #[part first, part second]
    let functionSection := both (·.functionSection)
    return {
      functionSection
      initializer := (both (·.initializer)).filter (!functionSection.contains ·)
      tableBodies := both (·.tableBodies)
      natCompareBodies := both (·.natCompareBodies)
      ofNatBodies := both (·.ofNatBodies)
      onceBodies := both (·.onceBodies)
      onceDependencies := both (·.onceDependencies) })

/--
The symbols of the functions of `lean.h` whose bodies `ToClight.headerBodies` adds to a lowered
unit that declares them: those of `EmitC.UIntHeaderClight.definitions` that
`ToClight.headerFunctionNames` does not list.
-/
def tableSymbols : Array String :=
  ((CertiLean.EmitC.UIntHeaderClight.definitions.map (·.symbol)).filter
    (!CertiLean.EmitC.ToClight.headerFunctionNames.contains ·)).toArray

end CertiLeanCertify
