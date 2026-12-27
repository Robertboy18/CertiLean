/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.OwnedClaim
public import CertiLean.EndToEnd.Rows.DropsInitial

/-!
# The owned-flow claim of a module from the initial memory

The owned-flow claim of a module (`Closing.Input.ContractModuleCallRefinesOnPrims` at the entry
precondition `OwnedFlow.CallPre` of the tables `OwnedFlow.flagsOf` and `OwnedFlow.objectsOf`)
holds from the initial memory and the empty source heap at an entry whose parameters all have
scalar types (`scalarParameters`). Its argument list has no owned object (every argument is a
scalar), the empty heap has no object, so every heap fact of `OwnedFlow.CallPre` holds with no
frame (`OwnedFlow.callPre_of_empty`); no parameter has an object type
(`Direct.isObjectType_eq_false_of_isScalarType`); the cost of the declaration has room
(`1 + cost < 2 ^ 31`). With `Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns` this gives
`CountedDropsModuleInitialRunsAtPrims`
(`Closing.Input.ContractModuleCallRefinesOnPrims.ownedInitialRuns`). It holds for every program,
module, function, declaration and body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- **The precondition of an owned-flow call holds at an empty heap and scalar arguments.** At a
state whose heap has no object (`empty`), arguments that are all scalars (`scalars`), a signature
whose cost has room (`room`) and object flags of the parameters that are all `false` (`unboxed`),
`OwnedFlow.CallPre` holds with the empty frame: the owned arguments are scalars, so they hold no
token; the invariant relates the state to itself (`Source.Ownership.Invariant.Rel.refl`) and each
heap fact quantifies over the (no) objects of the heap. -/
theorem OwnedFlow.callPre_of_empty {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool} {name : Name} {values : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (empty : ∀ address, state.heap address = none)
    (scalars : ∀ value ∈ values, ∃ s, value = .scalar s)
    (room : ∀ flags cost, signature name = some (flags, cost) → 1 + cost < 2 ^ 31)
    (unboxed : ∀ object ∈ (objects name).1, object = false) :
    OwnedFlow.CallPre signature objects name values state := by
  have none : ∀ address object, state.heap address = some object → False :=
    fun address _ lookup => nomatch (empty address).symm.trans lookup
  intro flags cost named
  refine ⟨[], ⟨CertiLean.Source.Ownership.Invariant.Rel.refl state,
      fun address object lookup => (none address object lookup).elim,
      fun address object _ lookup _ => (none address object lookup).elim,
      fun address member => ?_⟩,
    ⟨fun address object lookup => (none address object lookup).elim,
      fun address object lookup => (none address object lookup).elim⟩,
    fun address object lookup => (none address object lookup).elim, room flags cost named,
    fun argument member scalar same => ?_⟩
  · rw [List.append_nil] at member
    obtain ⟨_, same⟩ := scalars _ ((CertiLean.Runtime.ownedArguments_sublist flags values).subset
      member)
    exact nomatch same
  · exact nomatch unboxed true (List.of_mem_zip member).1

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- A scalar type is no object type: `Initialization.isScalarType` and `Direct.isObjectType` read
the same supported type (`Correspondence.SupportedType.ofExpr?`), and no supported type is in both
lists. -/
theorem _root_.CertiLean.EmitC.Direct.isObjectType_eq_false_of_isScalarType {type : Expr}
    (scalar : Initialization.isScalarType type = true) : Direct.isObjectType type = false := by
  unfold Initialization.isScalarType at scalar
  unfold Direct.isObjectType
  split at scalar <;> simp_all

/-- **The owned-flow claim of a module holds from the initial memory and the empty source heap at
an entry with scalar parameters.** For a declaration that `P` finds under its own name (`lookup`),
whose parameters all have scalar types (`scalars`) and whose cost has room (`room`), the claim at
the entry precondition `OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)`
gives `CountedDropsModuleInitialRunsAtPrims`: it is
`Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns`, whose precondition holds at the empty
heap of the initial world (`GroundValueInitialWorld.heap_eq_none`), the scalar arguments
(`ParametersTyped.scalar_of_scalarParameters`), the cost `costs declaration.name` of
`OwnedFlow.flagsOf` and the object flags of `OwnedFlow.objectsOf`, none of which is set
(`Direct.isObjectType_eq_false_of_isScalarType`) (`OwnedFlow.callPre_of_empty`). -/
theorem Closing.Input.ContractModuleCallRefinesOnPrims.ownedInitialRuns
    {primitives : CertiLean.Runtime.Primitives} {costs : Name → Nat}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (lookup : P.find? (·.name == declaration.name) = some declaration)
    (scalars : scalarParameters declaration.params.toList = true)
    (room : 1 + costs declaration.name < 2 ^ 31)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : Closing.Input.ContractModuleCallRefinesOnPrims primitives
      (OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)) base ghostOf
      program projectionIds P function declaration code) :
    CountedDropsModuleInitialRunsAtPrims primitives base ghostOf program projectionIds P function
      declaration code :=
  Closing.Input.ContractModuleCallRefinesOnPrims.initialRuns
    (fun _ _ _ _ _ world typed => OwnedFlow.callPre_of_empty world.heap_eq_none
      (typed.scalar_of_scalarParameters scalars)
      (fun flags cost named => by
        simp only [OwnedFlow.flagsOf, lookup, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at named
        exact named.2 ▸ room)
      (fun object member => by
        simp only [OwnedFlow.objectsOf, lookup] at member
        obtain ⟨parameter, inParameters, rfl⟩ := List.mem_map.1 member
        exact Direct.isObjectType_eq_false_of_isScalarType
          (List.all_eq_true.1 scalars parameter inParameters)))
    found refines

end CertiLean.EndToEnd
