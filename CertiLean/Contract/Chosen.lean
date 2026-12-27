/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.MallocGhost
public import CertiLean.Simulation.Concrete.Data.OneResult
public import CertiLean.Simulation.Contract

/-!
# A runtime with one result per call that meets the contracts

A C function has one result and leaves one memory from the same arguments and memory (`OneResult`, for the external
functions of CompCert the property `ec_determ`). The premise of the claims about the runtime
(`ContractLayer.IncludesOf`) asks for some outcome of a rule, so a runtime of this kind can meet it, also where the rule
leaves the outcome open:

* `ContractLayer.Chosen`: for each call that a contract admits one outcome of its rule.
* `ContractLayer.includesOf_chosen`: a runtime with these calls meets the contracts.
* `ContractLayer.oneResult_chosen`: it has one result per call, when the contracts are about distinct C functions, and
  each has one part or one outcome (`Contract.Entry.Single`). For a contract with one part nothing has to be known about
  its rule.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **A contract that a runtime with one result per call can meet** at the ghost: all outcomes are one part, or the
rule has one outcome for each call. A contract with more parts and more outcomes asks for several results of one call:
one for each answer of the system, or one for each choice of the changes of other threads. -/
def Contract.Entry.Single (entry : Contract.Entry) (ghost : MpzGhost) : Prop :=
  entry.parts = (· = .all) ∨
    ∀ ⦃args : List Value⦄ ⦃m : Memory.State⦄ ⦃v v' : Value⦄ ⦃out out' : Memory.State⦄,
      entry.rule ghost args m v out → entry.rule ghost args m v' out' → v = v' ∧ out = out'

namespace ContractLayer

/-- One outcome for each call that a rule admits in a part. -/
inductive Chosen (entries : List Contract.Entry) (ghost : MpzGhost) (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State → Prop
  | call {entry : Contract.Entry} {part : Contract.Outcomes} {external : Clight.ExternalFunction}
      {args : List Value} {m out : Memory.State} {trace : base.Trace} {v : Value} (member : entry ∈ entries)
      (is : entry.parts part) (external_eq : external = entry.external) (trace_eq : trace = base.emptyTrace)
      (admits : ∃ p : Value × Memory.State, entry.rule ghost args m p.1 p.2 ∧ part ghost args m p.1 p.2)
      (value_eq : v = admits.choose.1) (memory_eq : out = admits.choose.2) :
      Chosen entries ghost base external args m trace v out

/-- **A runtime with the chosen calls meets the contracts.** -/
theorem includesOf_chosen (entries : List Contract.Entry) (ghost : MpzGhost) (base : Runtime.Interface) :
    IncludesOf entries (externalUnion base (Chosen entries ghost base)) ghost := by
  refine ⟨@fun entry member part is args m out v rule inside => ?_⟩
  have admits : ∃ p : Value × Memory.State, entry.rule ghost args m p.1 p.2 ∧ part ghost args m p.1 p.2 :=
    ⟨(v, out), rule, inside⟩
  exact ⟨admits.choose.1, admits.choose.2, admits.choose_spec.1, admits.choose_spec.2,
    .inr (.call member is rfl rfl admits rfl rfl)⟩

/-- **And it has one result per call**, when the base has it, the contracts are about distinct C functions of which the
base has no calls, and each of them can be met by such a runtime (`Contract.Entry.Single`). -/
theorem oneResult_chosen {entries : List Contract.Entry} {ghost : MpzGhost} {base : Runtime.Interface}
    {functions : List Clight.ExternalFunction} (runs : OneResult base functions)
    (distinct : (entries.map Contract.Entry.external).Nodup)
    (single : ∀ ⦃entry⦄, entry ∈ entries → entry.Single ghost)
    (apart : ∀ external ∈ entries.map Contract.Entry.external, external ∉ functions) :
    OneResult (externalUnion base (Chosen entries ghost base))
      (functions ++ entries.map Contract.Entry.external) := by
  have pairs := (List.pairwise_map.mp distinct).imp
    (S := fun e e' => Contract.Entry.external e = Contract.Entry.external e' → e = e')
    fun ne same => absurd same ne
  have same_of := pairs.forall_of_forall_of_flip (fun _ _ _ => rfl)
    (pairs.imp fun same eq => (same eq.symm).symm)
  refine runs.union (fun call => ?_) (fun first second => ?_) apart
  · obtain ⟨member, -, rfl, -⟩ := call
    exact List.mem_map_of_mem member
  · obtain ⟨here, is, same, empty, admits, value, memory⟩ := first
    obtain ⟨there, is', same', empty', admits', value', memory'⟩ := second
    obtain rfl := same_of here there (same.symm.trans same')
    refine ⟨empty.trans empty'.symm, ?_⟩
    rcases single here with whole | one
    · rw [whole] at is is'
      obtain rfl := is
      obtain rfl := is'
      exact ⟨value.trans value'.symm, memory.trans memory'.symm⟩
    · rw [value, value', memory, memory']
      exact one admits.choose_spec.1 admits'.choose_spec.1

end ContractLayer

end CertiLean.CompCert.V318.Concrete.Runtime
