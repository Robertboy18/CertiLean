/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Instruction.Rows

public import CertiLean.Tactic.Certify.Calls
public import CertiLean.Tactic.Certify.Instruction.Rows

/-!
# The instruction nodes of the call route

The header nodes of the call route (`Calls.headerNodes`) are the functions of `lean.h` whose bodies
the lowered C file takes from its tables and that a body calls through the C symbol of a Lean
`@[extern]` function with a header row. The C file also calls functions of the header of the
program for instructions (`Tactic.Certify.InstructionRows`): a `Nat` literal `n` below `2 ^ 32` is
`lean_unsigned_to_nat(n)`. `instructionNodes` gives the call route a node for such a call, a leaf
of the call graph (`Calls.graph`) of both clients, `callsTotal` and `certified_decide`
(`Tactic.Decide.callsConstantTotal?`):

* `lean_unsigned_to_nat`, which the header of the program defines (the lowered file does not):
  its membership is `Closing.Input.unsignedToNat_mem` and its `Computes` theorem
  `Closing.Input.unsignedToNat_computes`, at every runtime interface, whose result
  `.long (taggedWord value.toNat)` is the tagged `Nat` of the argument (`Calls.taggedNat?`).

An instruction node has no link (`Calls.headerLinks`): the line and callee routes
(`Calls.lineHeaders`) do not take it, since its call is an instruction of the body, not a call of a
Lean function through `standardExtern`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify.InstructionRows

/-- Whether a lowered body of `evaluation` calls the identifier `identifier`
(`statementCalls`). -/
def bodiesCall (evaluation : Evaluation) (identifier : Clight.Ident) : Bool :=
  evaluation.definitions.any fun definition =>
    match statementCalls definition.lowered.function.body with
    | .ok calls => calls.contains identifier
    | .error _ => false

/-- The instruction nodes of the lowered file of `evaluation`, with the membership proofs over
`input`, a `Closing.Input` of `evaluation`: the node of `lean_unsigned_to_nat` at its LP64
identifier when a lowered body calls it (`bodiesCall`) and the lowered file does not define it.
Its function is `lp64UnsignedToNatFunction`, its row names `UInt32.toNat`, the symbol and
`Closing.Input.unsignedToNat_computes`, and its membership is `Closing.Input.unsignedToNat_mem`
over `input`, the input at which `Calls.headerApplication` applies the row's theorem. -/
def instructionNodes (evaluation : Evaluation) (input : Expr) : MetaM (List HeaderNode) := do
  let symbol := LiteralInlineClight.unsignedToNatName
  let identifier := LP64ClightContext.sourceIdentifier symbol
  unless bodiesCall evaluation identifier &&
      (evaluation.lowered.definitions.lookup identifier).isNone do
    return []
  return [{
    identifier, function := lp64UnsignedToNatFunction
    row := { function := ``UInt32.toNat, symbol
             computes := ``Closing.Input.unsignedToNat_computes }
    identifiers := []
    member := mkApp (mkConst ``Closing.Input.unsignedToNat_mem) input }]

end CertiLean.Tactic.Certify.Calls
