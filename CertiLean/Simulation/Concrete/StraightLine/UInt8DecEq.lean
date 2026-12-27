/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.UInt8DecEq
public import CertiLean.Simulation.Concrete.Call.Header

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Concrete execution of `lean_uint8_dec_eq`

The source call `UInt8.decEq a b` of the modeled externs (`Source.Model.Prim`) keeps the
state and returns the Boolean `a = b` as a `uint8` scalar (`UInt8DecEq.exists_of_prim`). The
Clight1 definition `UInt8DecEqHeaderClight.function` of the static inline `lean_uint8_dec_eq`
runs it in the concrete model `clightModel program runtime`; it is the header row
`UIntHeaderClight.decEq .uint8`, whose call `Computes` the Boolean
(`Tactic.Header.UInt8.computes_decEq`):

* `UInt8DecEq.clightCallRun`: every source call has a `ClightCallRun` of the function
  (`Header.ClightCallRun.of_computes` of the row).
* `UInt8DecEq.callsRefine`: a call relation whose calls of `UInt8.decEq` are calls of
  `Source.Model.Prim` refines (`CallsRefine`) over `UInt8DecEq.functions`, which maps
  `UInt8.decEq` alone to the function.
* `UInt8DecEq.callsRefine_prim`: in particular `Source.Model.prim` refines over
  `UInt8DecEq.functions`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The arguments whose words of the kinds `[.uint8, .uint8]` are `a` and `b`
(`Source.RowKind.words?`) are the unboxed scalars `a` and `b`. -/
theorem arguments_eq_of_words? {arguments : List CertiLean.Runtime.Value} {a b : UInt8}
    (decoded : Source.RowKind.words? [.uint8, .uint8] arguments = some (a, b, ())) :
    arguments = [.scalar (.uint8 a), .scalar (.uint8 b)] := by
  rcases arguments with _ | ⟨_ | _ | ⟨first⟩, _ | ⟨_ | _ | ⟨second⟩, _ | _⟩⟩ <;>
    simp [Source.RowKind.words?] at decoded
  cases first <;> cases second <;>
    simp [Source.RowKind.word?, Source.ScalarKind.word?] at decoded
  obtain ⟨rfl, rfl⟩ := decoded
  rfl

/-- A call of `UInt8.decEq` of the modeled externs (`Source.Model.Prim`), the row
`Source.Rows.uint8DecEq`, is on `uint8` scalars `a` and `b`, keeps the state and returns
`decide (a = b)` as a `uint8` scalar. -/
theorem exists_of_prim
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Source.Model.Prim ``UInt8.decEq arguments state finalState result) :
    ∃ a b : UInt8, arguments = [.scalar (.uint8 a), .scalar (.uint8 b)] ∧
      finalState = state ∧ result = Source.Model.boolVal (decide (a = b)) := by
  generalize name_eq : ``UInt8.decEq = name at call
  cases call <;> first
    | exact absurd name_eq (by decide)
    | exact absurd name_eq (Source.Model.IntOp.name_ne (by decide +kernel))
    | (rename_i named ne _
       subst name_eq named
       exact absurd (by decide +kernel) ne)
    | (rename_i call
       subst name_eq
       obtain ⟨row, words, w, found, decoded, evaluated, rfl⟩ :=
         Source.Model.rowCall?_eq_some call
       have lookup : Source.rowOf? ``UInt8.decEq = some Source.Rows.uint8DecEq := rfl
       obtain rfl := Option.some.inj (found.symm.trans lookup)
       obtain ⟨a, b, ⟨⟩⟩ := words
       obtain rfl := Option.some.inj evaluated
       exact ⟨a, b, arguments_eq_of_words? decoded, rfl, rfl⟩)
    | (subst name_eq
       have member := Source.ScalarKind.mem_narrowToNatNames
         ‹Source.ScalarKind.narrowToNat? _ = some _›
       exact absurd member (by decide +kernel))
    | (rename_i named
       subst name_eq
       exact absurd (Source.ScalarKind.ofNatName_mem named) (by decide +kernel))
    | (subst name_eq
       exact absurd (Source.ScalarKind.ofIntName_mem ‹Source.ScalarKind.ofIntName _ = _›)
         (by decide +kernel))
    | (subst name_eq
       exact absurd (Source.ScalarKind.ofBitVecName_mem ‹Source.ScalarKind.ofBitVecName _ = _›)
         (by decide +kernel))

/--
Every source call `UInt8.decEq a b` (`Source.Model.Prim ``UInt8.decEq arguments state
finalState result`) has a `ClightCallRun` of `UInt8DecEqHeaderClight.function first second` for
distinct `first` and `second`: the related arguments are `a.toUInt32` and `b.toUInt32`, the run
preserves every block of the calling memory, and its result represents `decide (a = b)`. The
function is the header row `UIntHeaderClight.decEq .uint8` (`Tactic.Header.UInt8.computes_decEq`).
-/
theorem clightCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {first second : Clight.Ident}
    (distinct : first ≠ second)
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    {sourceResult : CertiLean.Runtime.Value}
    (call : Source.Model.Prim ``UInt8.decEq arguments state finalState sourceResult) :
    ClightCallRun program runtime projectionIds (UInt8DecEqHeaderClight.function first second)
      (GeneratedValueType · Lean.Compiler.LCNF.ImpureType.uint8) arguments state finalState
      sourceResult := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := exists_of_prim call
  refine Header.ClightCallRun.of_computes (fun _ argumentValues argumentsRelation => ?_)
    (.scalar (.uint8 _))
  rcases argumentsRelation with _ | ⟨⟨firstRepresentation, _⟩, rest⟩
  rcases rest with _ | ⟨⟨secondRepresentation, _⟩, rest⟩
  cases rest
  cases firstRepresentation
  cases secondRepresentation
  refine ⟨_, Tactic.Header.UInt8.computes_decEq distinct a b, fun _ => ?_⟩
  by_cases equality : a = b <;> simp only [Source.Model.boolVal, equality, decide_true,
    decide_false, ↓reduceIte] <;> exact ⟨.uint8 _, trivial⟩

/--
The Clight functions of the calls of `lean_uint8_dec_eq` alone: `UInt8.decEq` maps to
`UInt8DecEqHeaderClight.function first second`, and no other name maps to a function.
-/
def functions (first second : Clight.Ident) : Name → Option Clight.Function :=
  fun name =>
    if name = ``UInt8.decEq then some (UInt8DecEqHeaderClight.function first second) else none

/-- A name that `functions first second` maps is `UInt8.decEq`, mapped to its function. -/
theorem eq_of_functions_eq_some
    {first second : Clight.Ident}
    {name : Name}
    {function : Clight.Function}
    (lookup : functions first second name = some function) :
    name = ``UInt8.decEq ∧ function = UInt8DecEqHeaderClight.function first second := by
  unfold functions at lookup
  split at lookup
  · exact ⟨‹name = ``UInt8.decEq›, (Option.some.inj lookup).symm⟩
  · cases lookup

/--
A call relation `calls` whose calls of `UInt8.decEq` are calls of `Source.Model.Prim` refines
(`CallsRefine`) over `functions first second`, for every module `P` whose declarations named
`UInt8.decEq` have the representation of `UInt8`, and distinct `first` and `second`: such a call
keeps the state, and `clightCallRun` runs it with a `UInt8` result.
-/
theorem callsRefine
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {first second : Clight.Ident}
    (distinct : first ≠ second)
    (declaredType :
      ∀ d ∈ P, d.name = ``UInt8.decEq →
        Direct.ofImpureType d.type = Direct.ofImpureType Lean.Compiler.LCNF.ImpureType.uint8)
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls_uint8DecEq :
      ∀ arguments state finalState result,
        calls ``UInt8.decEq arguments state finalState result →
          Source.Model.Prim ``UInt8.decEq arguments state finalState result) :
    CallsRefine program runtime projectionIds P (functions first second) calls := by
  intro name arguments state finalState result ⟨_, sourceCall⟩ function lookup
  obtain ⟨rfl, rfl⟩ := eq_of_functions_eq_some lookup
  have call := calls_uint8DecEq arguments state finalState result sourceCall
  refine ⟨?_, (clightCallRun program runtime projectionIds distinct call).mono fun typed _ => ?_⟩
  · obtain ⟨_, _, _, rfl, _⟩ := exists_of_prim call
    intro _
    rfl
  · obtain ⟨d, member, named⟩ := ‹∃ d ∈ P, d.name = ``UInt8.decEq›
    exact ⟨d, member, named, typed.ofSameEmission (declaredType d member named)⟩

/--
The modeled externs (`Source.Model.prim`) refine (`CallsRefine`) over `functions first
second` for every module `P` whose declarations named `UInt8.decEq` have the representation of
`UInt8`, and distinct `first` and `second`.
-/
theorem callsRefine_prim
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {first second : Clight.Ident}
    (distinct : first ≠ second)
    (declaredType :
      ∀ d ∈ P, d.name = ``UInt8.decEq →
        Direct.ofImpureType d.type = Direct.ofImpureType Lean.Compiler.LCNF.ImpureType.uint8) :
    CallsRefine program runtime projectionIds P (functions first second) Source.Model.prim :=
  callsRefine program runtime projectionIds distinct declaredType fun _ _ _ _ call => call

end CertiLean.CompCert.V318.Concrete.Runtime.UInt8DecEq
