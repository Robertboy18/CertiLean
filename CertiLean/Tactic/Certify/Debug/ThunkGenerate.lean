/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Publish
public meta import CertiLean.Quote.LCNF
public import CertiLean.Tactic.Certify.Debug.ThunkClaim

/-!
# Verifying compiler-generated thunks in debug wrappers

The ordinary counted route verifies the callback's two members in the
same recorded translation unit. The quoted arguments below are witnesses
for kernel-checked equalities, so matching a syntactic pattern never
suffices to justify the result.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Forward the quotation error rather than omitting any recorded field. -/
private def quoteThunk (term : Quote.QuoteM Expr) : MetaM Expr :=
  match term with
  | .ok e => pure e
  | .error reason => throwError "{reason}"

/-- The proofs associated with a recorded host call and its two local
continuation bodies. The caller proof is valid for every cell map. -/
structure CheckedThunk where
  outer : Expr
  inner : Expr
  function : Expr
  returns : Expr
  verified : Expr

/-- Check the thunk at an actual member of the file, using all of the
file's layout switches for the counted callback. -/
def checkThunk? (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (hostInput : Expr) (member : Decl .impure) :
    TermElabM (Option CheckedThunk) := do
  let e := ctx.evaluation
  let [ms, world] := member.params.toList | return none
  unless world.type.isVoid && !ms.type.isVoid do return none
  let .code (.let build (.let host (.return out))) := member.value | return none
  let .pap callback #[.erased] := build.value | return none
  let .fap ``dbgSleep #[.erased, .fvar duration, .fvar closure] := host.value | return none
  unless out == host.fvarId && duration == ms.fvarId && closure == build.fvarId &&
      ms.fvarId != world.fvarId && ms.fvarId != build.fvarId do return none
  let some index := e.definitions.findIdx? (·.declaration.name == callback) | return none
  let members := CountedRoute.membersOf e index
  let [outer, inner] := CountedRoute.declarationsOf e members | return none
  let [x, y] := outer.params.toList | return none
  let [a, b] := inner.params.toList | return none
  let .code (.let call (.return result)) := outer.value | return none
  let .fap callee #[.fvar left, .fvar right] := call.value | return none
  unless callee == inner.name && result == call.fvarId &&
      left == x.fvarId && right == y.fvarId do return none
  let .code (.let ctor (.return tag)) := inner.value | return none
  let .ctor info #[] := ctor.value | return none
  unless tag == ctor.fvarId && info.isScalar && info.cidx == 0 do return none
  let sub := ns ++ `callback
  let aux := { ctx with f := callback, members }
  let input ← CountedRoute.addInput hooks aux sub callback index
  CountedRoute.addAliases hooks sub callback input
  let need := p.adjust (CountedRoute.needsOf e p.targets.selected.plan.bodies)
  let claim ← CountedRoute.certifyModule hooks aux recording sub input need false false false
  let [first, second] := claim.inputs | throwError "expected two inputs for the forwarding thunk"
  let param := fun q => quoteThunk (Quote.quoteParam q)
  let localDecl := fun d => quoteThunk (Quote.quoteLetDecl d)
  let (_, function) ← finishChecks <| mkAppN (mkConst ``Debug.Thunk.executes)
    #[first, second, ← param x, ← param y, ← param a, ← param b, ← localDecl call,
      ← localDecl ctor, Quote.quoteCtorInfo info]
  let (_, caller) ← finishChecks <| mkAppN (mkConst ``Debug.Thunk.sleepReturnsAt)
    #[p.first, p.file, hostInput, toExpr callback, ← param ms, ← param world,
      ← localDecl build, ← localDecl host]
  return some ⟨first, second, function, caller, mkConst (sub ++ `refines)⟩

/-- A stand-alone wrapper has no cell reads. Its unconditional checked
call supplements the original result on general linked programs. -/
def thunkProof? (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (programs : Expr) : TermElabM (Option Expr) := do
  let [member] := CountedRoute.declarationsOf ctx.evaluation ctx.members | return none
  let some code ← checkThunk? p hooks ctx ns recording p.first member | return none
  let value := mkLambda `name .default (mkConst ``Name)
    (mkApp (mkConst ``CertiLean.Runtime.Value.tagged) (toExpr (0 : Nat)))
  let (_, proof) ← finishChecks <| mkAppN (mkConst ``Debug.thunkRuns)
    #[p.first, p.file, p.first, code.outer, code.inner, programs, code.function,
      mkApp code.returns value, code.verified]
  return some proof

end CertiLean.Tactic.Certify.TableRoute
