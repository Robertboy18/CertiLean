/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegenCertify.Certificate
import LeanCodegenTest.EndToEnd.EntryCheck.Module
import LeanCodegenTest.Codegen.TotalChar

/-!
# The module form of `certify --emit-certificate`, from the compiled module

`LeanCodegenCertify.Certificate.moduleForm` generates the module certificate of a function
(`EntryCheck.Route.module`) from its compiled module: the members that `Module.members?` reaches
from the function's index in the evaluation of its recording, each with the witness of the body
validator that `Body.search` finds with one call target per link and then per member, and the
links: the `lean.h` functions with a header row that the bodies call (`moduleLinkNames`), whose
call targets come first. The certificate is untrusted data; the consumer's kernel
decides `EntryCheck.moduleCheck` at it.

Here (`LeanCodegenTest.Codegen.Calls`):

* at `nextTwice` the generated entries are those of the worked instance `nextTwiceModule`
  (`LeanCodegenTest.EndToEnd.EntryCheck.Module`, whose `nextTwice_check` the kernel decides), with
  the fuel `callsFuel` and no link;
* at `callSame` (`same` once) and `usePick` (`pick` twice, the inner result passed to the outer
  call) the entries are the caller at the call target 1 and the callee at its own witness;
* at `addOne`, whose body calls only `UInt32.add` (`lean_uint32_add` of `lean.h`), the module is
  `addOne` alone with the link `UInt32.add` at the call target 0: the entries and the link of the
  worked instance `addOneModule` (whose `addOne_moduleCheck` the kernel decides);
* at `same`, which calls no function, the body reaches no other function of the module and no
  function of `lean.h`, and the generator says so.

At `LeanCodegenTest.Codegen.TotalChar.sumDigits`, which calls the member `digitValue` twice and
adds the results by `UInt32.add`, the links are the `lean.h` functions that the two bodies call,
before the two members in the call table.
-/

namespace LeanCodegenTest.EndToEnd.EntryCheck.ModuleForm

open Lean Meta LeanCodegenCertify.Certificate LeanCodegenTest.Codegen.Calls

/-- The indices and the witnesses (`Body.witnessFormat`) of a module form, with its fuel. -/
def entriesText : EntryForm → Option (List (Nat × String) × Nat)
  | .module entries depth _ =>
      some (entries.map fun (i, w) => (i, toString (LeanCodegen.Tactic.Body.witnessFormat w)), depth)
  | _ => none

/-- The module form at the pipeline input of `f`, as `entriesText`. -/
def generated (f : Name) : MetaM (Option (List (Nat × String) × Nat)) := do
  return entriesText (← moduleForm (mkConst (f ++ `codegen ++ `input)))

/-- The links of the module form at the pipeline input of `f`. -/
def generatedLinks (f : Name) : MetaM (Option (List Name)) := do
  return match ← moduleForm (mkConst (f ++ `codegen ++ `input)) with
    | .module _ _ links => some links
    | _ => none

/-- info: some ([(1, "call 1 (call 1 (leaf))"), (0, "cases [value (leaf), value (leaf), value (leaf)]")], 4096) -/
#guard_msgs in
#eval show MetaM _ from generated ``nextTwice

-- The generated entries at `nextTwice` are those of the worked instance, the fuel `callsFuel`.
/-- info: true -/
#guard_msgs in
#eval show MetaM _ from do
  return (← generated ``nextTwice) ==
    some (LeanCodegenTest.EndToEnd.EntryCheck.Module.nextTwiceModule.entries.map fun (i, w) =>
      (i, toString (LeanCodegen.Tactic.Body.witnessFormat w)), callsFuel)

/-- info: some ([(1, "call 1 (leaf)"), (0, "leaf")], 4096) -/
#guard_msgs in
#eval show MetaM _ from generated ``callSame

/-- info: some ([(1, "value (call 1 (call 1 (leaf)))"), (0, "cases [leaf, leaf]")], 4096) -/
#guard_msgs in
#eval show MetaM _ from generated ``usePick

/-- info: some ([(0, "value (call 0 (leaf))")], 4096) -/
#guard_msgs in
#eval show MetaM _ from generated ``addOne

/-- info: some [`UInt32.add] -/
#guard_msgs in
#eval show MetaM _ from generatedLinks ``addOne

-- The generated entries and links at `addOne` are those of the worked instance, the fuel
-- `callsFuel`.
/-- info: true -/
#guard_msgs in
#eval show MetaM _ from do
  return (← generated ``addOne) ==
      some (LeanCodegenTest.EndToEnd.EntryCheck.Module.addOneModule.entries.map fun (i, w) =>
        (i, toString (LeanCodegen.Tactic.Body.witnessFormat w)), callsFuel) &&
    (← generatedLinks ``addOne) ==
      some LeanCodegenTest.EndToEnd.EntryCheck.Module.addOneModule.links

/-- info: some [] -/
#guard_msgs in
#eval show MetaM _ from generatedLinks ``nextTwice

/--
error: the body calls no other function of its module and no function of lean.h (Tactic.Codegen.Module.members?, Header.rowBodyOf?)
-/
#guard_msgs in
#eval show MetaM _ from generated ``same

/-- info: some ([(1, "call 3 (call 3 (call 0 (leaf)))"), (0, "value (call 1 (leaf))")], 4096) -/
#guard_msgs in
#eval show MetaM _ from generated ``LeanCodegenTest.Codegen.TotalChar.sumDigits

/-- info: some [`UInt32.add, `UInt32.sub] -/
#guard_msgs in
#eval show MetaM _ from generatedLinks ``LeanCodegenTest.Codegen.TotalChar.sumDigits

end LeanCodegenTest.EndToEnd.EntryCheck.ModuleForm
