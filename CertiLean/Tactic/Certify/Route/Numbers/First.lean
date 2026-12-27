/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Decimal
public import CertiLean.Tactic.Certify.Route.Numbers.Stages

/-! # A decimal constant followed by numeric initializers

Only the first call may use the initial string bytes. Its result is
published before the numeric stages use the heap or the cell it wrote.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Whether the first call reads a decimal literal from the initialized globals. -/
def decimal : InitializerOrder → Bool
  | .fill u _ => decimalBody u.code
  | _ => false

/-- The contracts that only the initializers use: those of the conversions of big numbers
(`Contract.BigWord.entries`), and for a first decimal constant the one of the call that reads its
digits. -/
def used (order : InitializerOrder) : List Contract.Entry :=
  if decimal order then Contract.cstrToNatEntry :: Contract.BigWord.entries else Contract.BigWord.entries

/-- They are contracts that a claim can ask for. -/
theorem used_subset {order : InitializerOrder} ⦃entry : Contract.Entry⦄ (member : entry ∈ used order) :
    entry ∈ Closing.askedContracts := by
  refine Closing.initializerContracts_subset ?_
  unfold used at member
  split at member
  · exact member
  · exact List.mem_cons_of_mem _ member

macro_rules
  | `(tactic| known_contracts) => `(tactic| exact fun _ found => CertiLean.EndToEnd.NumberInit.used_subset found)

/-- A checked decimal initializer at the initial world, or a uniform sequence. -/
def Prepared (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (rt : Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (decls : List (Decl .impure)) (inits : List (Name × Clight.Ident))
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (order : InitializerOrder) : Prop :=
  if decimal order then
    match order with
    | .fill u rest => DecimalStart program inits u ∧
        Ready good program rt ids decls inits members pointers [u.cell] rest
    | _ => False
  else Ready good program rt ids decls inits members pointers [] order

/-- Run the initial call at the program baseline, in a runtime that meets the contracts `used`. The other
stages only read cells in the prefix published by that point. -/
theorem Prepared.launch {need : RouteConfig} {strings : Prop} {ghost : MpzGhost}
    {entry : BlockAllocation} {program : CheckedProgram} {rt : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {decls : List (Decl .impure)}
    {inits pointers : List (Name × Clight.Ident)} {members : List Closing.Input}
    {s last : CertiLean.Runtime.State} {value : Name → SourceValue}
    {reserved : Block → Prop} {m : Memory.State} {order : InitializerOrder}
    (framed : ghost.Framed) (all : need.MarksAll) [route : ghost.headed.Route entry]
    (data : DataRuntimeIncludes rt program ids) (contracts : ContractLayer.Includes rt ghost.headed)
    (meets : ContractLayer.IncludesOf (used order) rt ghost.headed)
    (initial : Global.initialMemory program.input = some m)
    (globals : ∀ id b, (Global.ofProgram program.input).findSymbol id = some b →
      b.toNat < entry.targetNext.toNat)
    (runs : Run value order.units s last)
    (ready : Prepared (WithCounts 0 (RouteTie need noCode strings ghost.headed entry))
      program rt ids decls inits members pointers order) :
    InitializerOrder.Launch need noCode strings ghost entry entry program rt ids inits members value
      pointers [] order s last reserved entry m := by
  unfold used at meets
  unfold Prepared at ready
  split at ready
  · rename_i h
    rw [ite_eq_left h] at meets
    cases order with
    | done | assign => contradiction
    | fill u rest =>
      obtain ⟨head, tail⟩ := ready
      obtain ⟨d, _, body, _⟩ := decimalBody_sound h
      have ordinary : cast? u.code = none := by rw [body]; rfl
      simp only [InitializerOrder.units] at runs
      cases runs with
      | cons source mark later =>
        rw [machine, ordinary] at source
        have step := head.2 need noCode strings ghost entry rt ids members pointers value reserved s m
          framed route
          (meets.mono fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self) initial globals
        exact step.launch source mark (tail.stages (meets.mono (List.subset_cons_self _ _)) framed all
          data contracts globals later)
  · rename_i h
    rw [ite_eq_right h] at meets
    exact (ready.stages meets framed all data contracts globals runs).launch

end CertiLean.EndToEnd.NumberInit
