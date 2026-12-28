/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Adapt
public import CertiLean.Contract.Counted.TableProfile

/-!
# Transport of the single-node checks of the counted route

A call of a mapped function needs the ordinary primitive law at that name.
A call of an ordinary table needs the absence of other primitive choices
there. No global condition on all primitive calls is needed.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {p q : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {tails drops : Bool}
  {module : BodyModule program functions} {d : LetDecl .impure}
  {profile : RouteProfile program runtime ids runtimeHeader p}
  {node : BodyWitness} {code : Code .impure}

/-- A return reads no operation of the model. -/
private theorem terminal (a : BodyProfile program runtime ids runtimeHeader p)
    (b : BodyProfile program runtime ids runtimeHeader q)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (drops : Bool) (w : BodyWitness) :
    module.checkBody a P callee true drops false w RouteWitness.stop =
      module.checkBody b P callee true drops false w RouteWitness.stop := by
  cases w <;> rfl

/-- A single non-call node uses the same checks after the change of operations. -/
private theorem plain
    (same : q = { p with call := q.call, applyClosure := q.applyClosure })
    (rest : RouteWitness.rest? code = some RouteWitness.stop)
    (ordinary : match node with
      | .call .. | .arrayCall .. | .rowCall .. => False
      | _ => True)
    (valid : RouteWitness.nodeCheck profile module P callee drops node code = true) :
    CalleeBodyReadyWith certified program runtime ids P q functions callee true
      module.statics module.cells tails drops code := by
  rw [same]
  apply BodyModule.validateAtWith_sound
    (profile := (profile.withCalls q.call q.applyClosure).toBodyProfile) (witness := node)
  have ends := terminal profile.toBodyProfile
    (profile.withCalls q.call q.applyClosure).toBodyProfile module P callee drops
  unfold RouteWitness.nodeCheck BodyModule.validateAtWith BodyModule.checkAtWith at valid
  unfold BodyModule.validateAtWith BodyModule.checkAtWith
  have move : module.checkBody profile.toBodyProfile P callee true drops false node code =
      module.checkBody (profile.withCalls q.call q.applyClosure).toBodyProfile P callee
        true drops false node code := by
    cases code <;> simp only [RouteWitness.rest?, Option.some.injEq] at rest <;> try contradiction
    all_goals subst_vars
    all_goals cases node <;> try contradiction
    all_goals first | rfl | (simp only [BodyModule.checkBody, ends] <;> try rfl)
    case «let».value =>
      simp only [BodyProfile.checkValueNode, BodyProfile.checkValue,
        BodyProfile.checkScalarConstructor, RouteProfile.withCalls, Option.isSome_map]
      rfl
    case «let».setters =>
      rename_i d _
      rw [show ScalarSetChain.strip d.fvarId RouteWitness.stop = RouteWitness.stop from rfl, ends]
      simp only [BodyProfile.checkSetters, RouteProfile.withCalls]
    case «let».pap =>
      simp only [BodyProfile.checkPap, RouteProfile.withCalls]
      cases profile.partialApplications <;> rfl
    case dec.rc =>
      simp only [RouteProfile.withCalls, Option.isSome_map]
  rwa [move] at valid

/-- The two local conditions discharge every isolated node used in a route witness. -/
theorem validates_of_available
    (same : q = { p with call := q.call, applyClosure := q.applyClosure })
    (mapped : ∀ name fn, functions name = some fn →
      ∀ args s t v, q.call name args s t v → Source.Model.Prim name args s t v)
    (absent : Available profile q) (kept : PreservesPresented profile q)
    (noRows : profile.rowResults = none) :
    RouteWitness.Validates certified profile module P callee tails drops q := by
  intro node code rest valid
  cases node with
  | call i next =>
    cases code <;> try contradiction
    case «let» d restCode =>
      obtain rfl := Option.some.inj rest
      exact node_call mapped valid
    all_goals simp [RouteWitness.nodeCheck, BodyModule.validateAtWith, BodyModule.checkAtWith,
      BodyModule.checkBody] at valid
  | arrayCall next =>
    cases code <;> try contradiction
    case «let» d restCode =>
      obtain rfl := Option.some.inj rest
      exact node_arrayCall_of_available absent kept valid
    all_goals simp [RouteWitness.nodeCheck, BodyModule.validateAtWith, BodyModule.checkAtWith,
      BodyModule.checkBody] at valid
  | rowCall i next =>
    cases code <;> simp [RouteWitness.nodeCheck, BodyModule.validateAtWith, BodyModule.checkAtWith,
      BodyModule.checkBody, BodyModule.checkRowCall, noRows] at valid
  | _ => exact plain same rest (by trivial) valid

/-- The two local conditions discharge every isolated node used in a route witness. -/
theorem validates
    (same : q = { p with call := q.call, applyClosure := q.applyClosure })
    (mapped : ∀ name fn, functions name = some fn →
      ∀ args s t v, q.call name args s t v → Source.Model.Prim name args s t v)
    (absent : Absent q) (kept : PreservesPresented profile q)
    (noRows : profile.rowResults = none) :
    RouteWitness.Validates certified profile module P callee tails drops q :=
  validates_of_available same mapped absent.available kept noRows

end CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
