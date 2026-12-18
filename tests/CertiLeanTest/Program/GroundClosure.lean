/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground

/-!
# The ground route on a closure-valued instance

A closure-valued instance is a simple ground declaration whose global points to a static closure
(`lean_closure_object`): `m_rc = 0`, `m_other = 0`, the closure tag, the code pointer of its
function, `m_arity`, `m_num_fixed` and the fixed arguments as boxed scalars or addresses of
other statics. The reader `ToClight.pointerGroundValue?` reads it as `GroundValue.closure`, and
`certify_ground` adds `x.certified.ground` (`GroundRepresents.closure`: the memory of the program
holds that closure object, its code pointer the block of the function's symbol). The proofs
behind it (`Certificate.groundValue?_represents`, `Certificate.groundClosureObject_readback`) hold
for every closure object the reader reads; the instance here is one example.

The source reader `ToClight.groundOf?` reads the partial application of the body as the same
closure value, with the C name and arity of the function from the function table of the
evaluation (`ToClight.SourceGround.closure`), so the route also adds `x.certified.groundSource` and
`x.certified.groundRefines`: for every `globals` that gives the function that arity
(`ToClight.FunctionsAgree`), every run of the body returns that closure. The route also adds
`x.certified.groundFunctions`: the globals of the end-to-end claims of every input of the recording
(`bodyGlobals input.code (lineArity input.directContext)`) give the function that arity, and
`x.certified.groundClaim` (`Closing.GroundClaim`): the refinement at every `globals` and that
agreement, so at those globals the refinement has that premise proved
(`Closing.GroundClaim.at_input`). The test checks that the four exist.

`natAdd`, a closure of the imported `Nat.add`, has a recording whose C defines no function: no
`Closing.Input` (the input of one definition) has that recording, at either configuration. Its
claim still gives the initial-memory fact, from its first conjunct at `GlobalInfo.empty`.
-/

namespace CertiLeanTest.Program.GroundClosure

/-- A point with two natural-number coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- A closure-valued instance: its global points to a static closure. -/
instance instAddPoint : Add Point := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

certify_ground instAddPoint

/- The ground theorem of `instAddPoint` exists and its value is a closure, and `groundSource`, whose
value is that closure, `groundRefines`, `groundFunctions` and `groundClaim` exist. -/
run_meta do
  let env ← Lean.getEnv
  let some info := env.find? ``instAddPoint.certified.ground
    | throwError "certify_ground instAddPoint: instAddPoint.certified.ground is missing"
  unless (info.type.find? (·.isConstOf ``CertiLean.EmitC.ToClight.GroundValue.closure)).isSome do
    throwError "certify_ground instAddPoint: the value of instAddPoint.certified.ground is not a \
      closure"
  let some source := env.find? ``instAddPoint.certified.groundSource
    | throwError "certify_ground instAddPoint: instAddPoint.certified.groundSource is missing"
  unless (source.type.find?
      (·.isConstOf ``CertiLean.EmitC.ToClight.GroundValue.closure)).isSome do
    throwError "certify_ground instAddPoint: the value of instAddPoint.certified.groundSource is \
      not a closure"
  unless env.contains ``instAddPoint.certified.groundRefines do
    throwError "certify_ground instAddPoint: instAddPoint.certified.groundRefines is missing"
  unless env.contains ``instAddPoint.certified.groundFunctions do
    throwError "certify_ground instAddPoint: instAddPoint.certified.groundFunctions is missing"
  unless (env.find? ``instAddPoint.certified.groundClaim).any
      (·.type.isAppOf ``CertiLean.EndToEnd.Closing.GroundClaim) do
    throwError "certify_ground instAddPoint: instAddPoint.certified.groundClaim is missing or is \
      not a Closing.GroundClaim"

/-- At an input of the recording of `instAddPoint`, its claim is the refinement at the globals of
the end-to-end claims of the input, and those globals give the function of the closure its arity
(`Closing.GroundClaim.at_input`). -/
example (input : CertiLean.EndToEnd.Closing.Input)
    (same : input.recording = instAddPoint.certified.record) :=
  instAddPoint.certified.groundClaim.at_input input same

/-- A closure of the imported function `Nat.add`: its global points to a static closure of
`l_Nat_add___boxed`, which the C of the recording declares and does not define. -/
@[instance_reducible] def natAdd : Add Nat := ⟨Nat.add⟩

certify_ground natAdd

/-- No input has the recording of `natAdd`: its two declarations are simple ground values, which
emit no function definition (`Direct.emitFunctionDefinition` gives `none` on each at the function
table of the recording), so no evaluation of the recording has a function at any index. -/
example : ∀ input : CertiLean.EndToEnd.Closing.Input,
    input.recording = natAdd.certified.record → False := by
  rintro ⟨recording, evaluation, inlineClosure, valid, -, -, -, -, -, index, index_lt⟩ rfl
  obtain ⟨declaration, member, emitted, -⟩ :=
    valid.stages.definitions_valid _ (List.getElem_mem index_lt)
  generalize valid.functions_eq = resolved at emitted
  generalize evaluation.functions = functions at resolved emitted
  obtain rfl := Except.ok.inj (resolved.symm.trans natAdd.certified.groundValid.functions_eq)
  have simple : natAdd.certified.record.internalized.declarations.toList.all (fun declaration =>
      match CertiLean.EmitC.Direct.emitFunctionDefinition
        ((natAdd.certified.record.functionSection _ natAdd.certified.groundValid.functions_eq).context
          natAdd.certified.record.runtime) declaration with
      | .ok .none => true | _ => false) = true := by decide +kernel
  have emitsNone := List.all_eq_true.mp simple declaration member
  change (match CertiLean.EmitC.Direct.emitFunctionDefinition
      ((natAdd.certified.record.functionSection _ resolved).context natAdd.certified.record.runtime)
      declaration with
    | .ok .none => true | _ => false) = true at emitsNone
  rw [emitted] at emitsNone
  exact Bool.false_ne_true emitsNone

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram) in
/-- The initial-memory fact of `natAdd.certified.groundClaim`, with no input of its recording: the
first conjunct of `Closing.GroundClaim` (`GroundRefines` at every `globals`) at
`GlobalInfo.empty`. -/
example : ∃ memory, initialMemory natAdd.certified.groundCertificate.program = some memory ∧
    ∃ block word,
      (ofProgram natAdd.certified.groundCertificate.program).findSymbol
          (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
            "lp_certiLean_CertiLeanTest_Program_GroundClosure_natAdd") = some block ∧
      memory.load .int64 block 0 = some word ∧
      ∃ ground, GroundRepresents memory (ofProgram natAdd.certified.groundCertificate.program) word
        ground :=
  let ⟨memory, initialized, block, word, found, load, ground, represents, _⟩ :=
    natAdd.certified.groundClaim.1 CertiLean.GlobalInfo.empty
  ⟨memory, initialized, block, word, found, load, ground, represents⟩

/-- A closure-valued instance, certified beside a constant whose value has no closures. -/
instance instMulPoint : Mul Point := ⟨fun p q => ⟨p.x * q.x, p.y * q.y⟩⟩

/-- A constant whose value has no closures. -/
def pointName : String := "point"

certify_ground instMulPoint pointName

/- Beside `instMulPoint`, whose value is a closure, `pointName` keeps the map `fun _ => none` that it
has alone: it has `groundRefines` and no `groundClaim`, and `instMulPoint` has both. -/
run_meta do
  let env ← Lean.getEnv
  unless env.contains ``instMulPoint.certified.groundClaim do
    throwError "certify_ground instMulPoint pointName: instMulPoint.certified.groundClaim is missing"
  unless env.contains ``pointName.certified.groundRefines do
    throwError "certify_ground instMulPoint pointName: pointName.certified.groundRefines is missing"
  if env.contains (``pointName ++ `certified ++ `groundClaim) then
    throwError "certify_ground instMulPoint pointName: pointName.certified.groundClaim exists, so \
      pointName was read at the map of the closures of instMulPoint"

/-- The refinement of `pointName`, certified beside `instMulPoint`, at every `globals` and at the
map `fun _ => none` (the default of `GroundRefines`), as when it is certified alone. -/
example (globals : CertiLean.GlobalInfo) :
    CertiLean.EmitC.ToClight.GroundRefines instMulPoint.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundClosure_pointName" globals
      instMulPoint.certified.record.localDeclarations.toList
      ``CertiLeanTest.Program.GroundClosure.pointName :=
  pointName.certified.groundRefines globals

end CertiLeanTest.Program.GroundClosure
