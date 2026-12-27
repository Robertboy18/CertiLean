/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.External
public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The callees of the table of the exported `Nat` runtime functions

`NatExternal.natCallsRefineAt` takes the premise `defines`: the definition of the program at the
identifier of the C name of every operation of the table (`Source.Model.NatCallOp`) is an
`EF_external` of the contract of the operation. This module gives it from a check of the
program's definitions that the kernel evaluates.

* `NatExternal.callee op`: the external of the contract `Contract.NatCall.family.entry op` on
  `op.arity` parameters of type `lean_object *` with a `lean_object *` result, at the default
  calling convention: the signature of its contract (`Contract.NatCall.spec`).
* `NatExternal.Externals program`: at every operation `op`, the function that `program` defines at
  the identifier of `op.symbol` (`functionAt`) is none or `callee op`.
* `NatExternal.defines_of_externals`: in every program with distinct definition names,
  `Externals` gives the premise `defines` of `NatExternal.natCallsRefineAt`.

Scope: every program and every operation of the table. Whether the declaration that the C file
gives `op.symbol` is `callee op` is a fact of each program, which `Externals` states.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The Clight definition that a call of the operation `op` of the table runs: the `EF_external` of
the contract `Contract.NatCall.family.entry op` with `op.arity` parameters of type `lean_object *`
and a `lean_object *` result at the default calling convention. -/
def callee (op : Source.Model.NatCallOp) : Clight.Fundef :=
  .external (Contract.NatCall.family.entry op).external
    (List.replicate op.arity (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    Clight.defaultCallingConvention

/-- The definitions of `program` at the C names of the table: at every operation `op`, the function
that `program` defines at the identifier of `op.symbol` (`functionAt`) is none or `callee op`. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : Source.Model.NatCallOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- **The definitions at the C names of the table are the externals of their contracts.** In every
program with distinct definition names (`nodup`) whose definitions at the C names of the table are
none or the callees (`externals`), the definition at the identifier of the C name `op.symbol` of
every operation `op` is an `EF_external` of the contract `Contract.NatCall.family.entry op`: the
premise `defines` of `natCallsRefineAt`. -/
theorem defines_of_externals {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (externals : Externals program) :
    ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ program.input.definitions →
          ∃ parameterTypes resultType convention,
            fundef = .external (Contract.NatCall.family.entry op).external
              parameterTypes resultType convention := by
  intro op identifier fundef resolution member
  have same : LP64ClightContext.sourceIdentifier op.symbol = identifier :=
    Option.some.inj resolution
  subst same
  have found := functionAt_of_mem nodup member
  rcases externals op with absent | present
  · cases absent.symm.trans found
  · exact ⟨_, _, _, (Option.some.inj (present.symm.trans found)).symm⟩

end CertiLean.Tactic.Header.NatExternal
