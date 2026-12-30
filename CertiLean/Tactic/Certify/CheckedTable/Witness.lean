/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.Counted.Route
public import CertiLean.Contract.Counted.TableWitness

/-!
# Building witnesses for counted modules with an extra table

The extra table supplies a constructor expression for each recognized source
name. An ordinary suffix reuses the counted route, including its tail-call
and join checks. The kernel checks the generated term against the original
callee, declarations and Clight targets with `CheckedTable.Witness.check`.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Meta Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Calls of standard families are checked by the separate-family rule in
a profile extended with a new table. -/
def familyNames : NameSet :=
  (Source.Model.CallFamily.kinds.flatMap fun k => k.all.map k.name).foldl (·.insert ·) {}

/-- Build a witness for an impure body. Keep ordinary suffixes intact.
A missing target or unsupported prefix causes certification to fail. -/
private partial def build (opType : Expr) (op? : Name → Option Expr)
    (node? : Name → Option BodyWitness) (self : Name) (names : List (FVarId × Name))
    (code : Code .impure) : MetaM Expr := do
  let ctor := fun n => mkApp (mkConst n) opType
  let visit := build opType op? node? self names
  let needed : Code .impure → Bool := fun
    | .let d _ => match d.value with
      | .fap n _ => (op? n).isSome
      | _ => false
    | _ => false
  unless CountedRoute.anyNode needed code do
    match CountedRoute.witness node? self names code with
    | .ok w => return mkApp (ctor ``CheckedTable.Witness.ordinary) (← CountedRoute.witnessExpr w)
    | .error reason => throwError "{self}: {reason}"
  match code with
  | .cases arms =>
    let items ← arms.alts.toList.mapM fun arm => visit arm.getCode
    return mkApp (ctor ``CheckedTable.Witness.cases)
      (← mkListLit (ctor ``CheckedTable.Witness) items)
  | .let d next =>
    if let some suffix := RouteWitness.afterFill? true d next (boxes := true) then
      return mkApp (ctor ``CheckedTable.Witness.fill) (← visit suffix)
    let rest ← visit next
    match d.value with
    | .fap n _ =>
      if let some op := op? n then
        return mkApp2 (ctor ``CheckedTable.Witness.call) op rest
      if familyNames.contains n then return mkApp (ctor ``CheckedTable.Witness.family) rest
    | .sproj .. => return mkApp (ctor ``CheckedTable.Witness.projection) rest
    | .pap .. => return mkApp (ctor ``CheckedTable.Witness.pap) rest
    | .fvar .. => return mkApp (ctor ``CheckedTable.Witness.apply) rest
    | .unbox _ => return mkApp (ctor ``CheckedTable.Witness.unbox) rest
    | _ => pure ()
    match CountedRoute.letNode node? d with
    | .ok w => return mkApp2 (ctor ``CheckedTable.Witness.step) (← Body.witnessExpr w) rest
    | .error reason => throwError "{self}: {reason}"
  | .inc _ _ _ _ next | .dec _ 1 _ false _ next =>
    return mkApp (ctor ``CheckedTable.Witness.rc) (← visit next)
  | .sset _ _ _ _ _ next | .uset _ _ _ next | .setTag _ _ next =>
    return mkApp (ctor ``CheckedTable.Witness.store) (← visit next)
  | .del _ next => return mkApp (ctor ``CheckedTable.Witness.delete) (← visit next)
  | .jp decl next =>
    if let some (reuse, suffix) := CountedRoute.sharedFill? decl next then
      return mkApp2 (ctor ``CheckedTable.Witness.fillJoin) (← visit reuse) (← visit suffix)
    let body ← visit decl.value
    if CountedRoute.anyNode needed next then
      return mkApp2 (ctor ``CheckedTable.Witness.branch) body (← visit next)
    match CountedRoute.witness node? self names next with
    | .ok rest =>
      return mkApp2 (ctor ``CheckedTable.Witness.join) body (← CountedRoute.witnessExpr rest)
    | .error reason => throwError "{self}: {reason}"
  | _ => throwError "{self}: unsupported code before a table call at {codeText names code}"

/-- Build `CheckedTable.Witness opType` for a recorded declaration. The index
of a module call is its position in the actual list of checked targets. -/
def bodyWitness (opType : Expr) (op? : Name → Option Expr)
    (reads : CountedRoute.Reads) (target? : Name → Option Nat) (decl : Decl .impure) :
    MetaM Expr := do
  let .code code := decl.value | throwError "{decl.name} has no recorded body"
  build opType op? (reads.node? target?) decl.name (CountedRoute.localNames decl code) code

end CertiLean.Tactic.Certify.TableRoute
