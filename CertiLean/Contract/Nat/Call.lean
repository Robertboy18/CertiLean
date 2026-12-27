/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Arith
public import CertiLean.Source.Claim.NatCall

/-!
# The exported `Nat` runtime functions under one contract family

`Contract.NatCall.family` is the `Contract.Family` of the C functions of the table
`Source.Model.NatCallOp` (`lean_nat_shiftl`, the `static inline` wrapper of `lean.h:1891` over the
exported runtime function `lean_nat_big_shiftl`, `lean_nat_pred`, the `static inline` function of
`lean.h:3792` that subtracts one with `lean_nat_sub`, and the exported runtime functions
`lean_nat_pow`, `lean_nat_gcd`, `lean_nat_log2` and `lean_nat_powmod`, lean.h:1879-1883), each called
as an external, one member per operation. Each statement below is one proof
for every operation of the table; only the data of the table (`Source.Model.NatCallOp.symbol`,
`arity`, `apply`, `Guard`) is given per operation.

* `NatCall.spec`: the C function `op.symbol` on `op.arity` arguments of type `lean_object *`,
  with a `lean_object *` result.
* `NatCall.Domain`, `NatCall.Domain.unique`: the calls on which the contract states the result,
  arguments that the ghost reads as the numbers `ns` (pointwise) with `op.Guard ns`, and the number
  `op.apply ns` it must return, which the arguments fix. A guard is sufficient, not exact: the
  contract says nothing about the other calls.
* `NatCall.family`: the family, whose every call builds its result (`NatArith.Returns` at
  `Effect.built`: the tagged word below `2 ^ 63`, a fresh MPZ object from `2 ^ 63` on).
* `NatCall.domain_exists`: **non-vacuity.** Every domain has a call at `MpzGhost.ofExtent`: the
  tagged ones (`Source.Model.NatCallOp.guard_ones`).

The rows are explicit trusted contracts (docs/TRUST.md): nothing here relates them to the compiled
runtime functions; `domain_exists` shows that each contract has a call, not that the runtime
function meets it.

The row of the family (`contract_family_of` without `called_by`) names, for each member `op`, the
extern Lean function `op.name` that its C function implements.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

namespace Contract.NatCall

/-- The C function and signature of the runtime function of `op`: `op.symbol` on `op.arity`
arguments, all `lean_object *`, with a `lean_object *` result. -/
def spec (op : Source.Model.NatCallOp) : RuntimeHeaderClight.ExternalSpec :=
  ⟨op.symbol,
    List.replicate op.arity (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩

/-- The calls of the runtime function of `op` on which its contract states the result, with the
number `n` it returns: arguments that the ghost reads as the numbers `ns` at `memory`, with
`op.Guard ns`, and `n = op.apply ns`. The guard is sufficient, not exact. -/
def Domain (op : Source.Model.NatCallOp) (ghost : MpzGhost) (memory : Memory.State)
    (arguments : List Value) (n : Nat) : Prop :=
  ∃ ns, List.Forall₂ (fun x a => ghost.natOf memory x = some a) arguments ns ∧ op.Guard ns ∧
    n = op.apply ns

/-- The arguments of a call of the domain fix its number. -/
theorem Domain.unique {op : Source.Model.NatCallOp} {ghost : MpzGhost} {memory : Memory.State}
    {arguments : List Value} {n n' : Nat} (domain : Domain op ghost memory arguments n)
    (domain' : Domain op ghost memory arguments n') : n = n' := by
  obtain ⟨ns, reads, -, rfl⟩ := domain
  obtain ⟨ns', reads', -, rfl⟩ := domain'
  rw [List.Forall₂.unique (fun read read' => Option.some.inj (read.symm.trans read')) reads reads']

/-- The exported `Nat` runtime functions of the table as a `Contract.Family`: the domains
`Domain`, a built result on every call, and the outcomes `NatArith.Returns`. Its contracts are
`family.entries`, trusted: every call of a domain is assumed to return the tagged word below
`2 ^ 63` with the memory unchanged, otherwise one fresh MPZ object with every existing block
kept. -/
def family : Family Source.Model.NatCallOp Nat where
  all := Source.Model.NatCallOp.all
  mem_all := Source.Model.NatCallOp.mem_all
  spec := spec
  Domain := Domain
  effect := fun _ _ => .built
  Returns := NatArith.Returns
  domain_unique := Domain.unique
  result_eq := NatArith.Returns.result_eq
  returns_exists := fun satisfiable _ _ => NatArith.builds_exists satisfiable.allocates _

/-- **The domains are inhabited.** The runtime function of every operation has a call of its
domain at `MpzGhost.ofExtent`: the tagged ones, on which every guard holds. This is the
satisfiability of the contracts, not evidence that the runtime functions meet them. -/
theorem domain_exists (op : Source.Model.NatCallOp) :
    ∃ memory arguments n, Domain op MpzGhost.ofExtent memory arguments n := by
  have bound_eq : Source.Model.bound = 2 ^ 63 := rfl
  refine ⟨Memory.empty, List.replicate op.arity (.long (taggedWord 1)), _,
    List.replicate op.arity 1, ?_, op.guard_ones, rfl⟩
  generalize op.arity = k
  induction k with
  | zero => exact .nil
  | succ k tail =>
    exact .cons (MpzGhost.natOf_taggedWord _ _ (by rw [bound_eq]; decide)) tail

-- The row of the family: the C function of each operation implements its Lean function.
attribute [contract_family_of domain_exists Source.Model.NatCallOp.name] family

end Contract.NatCall

end CertiLean.CompCert.V318.Concrete.Runtime
