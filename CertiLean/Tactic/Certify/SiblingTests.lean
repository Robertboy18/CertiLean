/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.BoxPath
public import CertiLean.Tactic.Certify.TagCases
import all CertiLean.Tactic.Certify.TagCases

/-! # Source patterns for tests of sibling fields

First collect the slots that any arm of the selected constructor
may read. Split each corresponding field exactly once in the original
source telescope. Then replay just the branch at the chosen tags.
The checked path records fields in execution order, which need not
agree with the source order.
-/

public meta section
namespace CertiLean.Tactic.Certify.SiblingTests
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

private inductive Slot where
  | child (i : Nat)
  | byte (off : Nat)
  deriving BEq

private structure Read where
  slot : Slot
  cases? : Option (Cases .impure)

/-- No next read means a literal or a returned local. Every object
field read must be followed by a case split on that very local. -/
private def next? (root : FVarId) : Code .impure → Option (Option Read)
  | .return _ => some none
  | .let l body => do
    match l.value with
    | .lit _ =>
      guard (body matches .return _)
      return none
    | .oproj i x =>
      let .cases c := body | none
      guard (x == root && c.discr == l.fvarId)
      return some ⟨.child i, some c⟩
    | .sproj _ off x =>
      guard (x == root)
      match body with
      | .cases c =>
        guard (c.discr == l.fvarId)
        return some ⟨.byte off, some c⟩
      | .return _ => return some ⟨.byte off, none⟩
      | _ => none
    | _ => none
  | _ => none

private partial def collect (root : FVarId) (body : Code .impure) : Option (List Read) := do
  let some read ← next? root body | return []
  let some c := read.cases? | return [read]
  let children ← c.alts.toList.mapM fun a => collect root a.getCode
  return read :: children.flatten

private def root? : Code .impure → Option FVarId
  | .cases c => some c.discr
  | .let l _ => match l.value with
    | .oproj _ x | .sproj _ _ x => some x
    | _ => none
  | _ => none

/-- Leave single projections to the straight path checker. -/
def candidate (body : Code .impure) : Bool := Id.run do
  let some root := root? body | return false
  let arms := match body with
    | .cases c => c.alts.toList.map Alt.getCode
    | _ => [body]
  let some all := arms.mapM (collect root) | return false
  return all.any (fun reads => reads.length > 1)

private structure Pick where
  slot : Slot
  tag : Nat
  step : Expr

/-- Inspect the arm selected at the actual field value. Unread siblings
play no part in the execution proof or in the caller condition. -/
private partial def selected (root : FVarId) (picked : Array Pick) (code : Code .impure) :
    TermElabM (List Expr) := do
  let some read? := next? root code | throwError "expected a sibling projection"
  let some read := read? | return []
  let some pick := picked.find? (·.slot == read.slot) | throwError "missing source field"
  let some c := read.cases? | return [pick.step]
  let some arm := selectAlt? pick.tag c.alts.toList | throwError "missing alternative"
  return pick.step :: (← selected root picked arm)

private def infoExpr (ci : CtorInfo) : Expr :=
  mkApp5 (mkConst ``CtorInfo.mk) (toExpr ci.name) (mkRawNatLit ci.cidx)
    (mkRawNatLit ci.size) (mkRawNatLit ci.usize) (mkRawNatLit ci.ssize)

/-- Quantify all fields of a child before constructing its parent. -/
private def constructors (dom : Expr)
    (k : Name → Nat → Expr → TermElabM Expr) : TermElabM Expr := do
  let type ← whnf dom
  let .const name levels := type.getAppFn | throwError "expected an inductive type"
  let ind ← getConstInfoInduct name
  unless ind.numIndices == 0 && !ind.isUnsafe do throwError "expected an unindexed type"
  let mut all? := none
  for ctor in ind.ctors.reverse do
    let tag := (← getConstInfoCtor ctor).cidx
    let head := mkAppN (mkConst ctor levels) type.getAppArgs
    let arm ← k ctor tag head
    all? ← match all? with
      | none => pure (some arm)
      | some rest => some <$> mkAppM ``And.intro #[arm, rest]
  let some proof := all? | throwError "empty enumeration"
  return proof

private def splitField (dom : Expr) (read : Read)
    (k : Expr → Pick → TermElabM Expr) : TermElabM Expr :=
  constructors dom fun ctor tag head => do
    let step ← match read.slot with
      | .child slot => do
        let some c := read.cases? | throwError "expected a child switch"
        let info := (← TagCases.layout c ctor tag).ctorInfo
        pure (mkApp2 (mkConst ``ProjectTest.Sibling.tag) (mkRawNatLit slot) (infoExpr info))
      | .byte off => do
        unless (← getConstInfoCtor ctor).numFields == 0 && tag < 256 do
          throwError "expected a byte enumeration"
        pure (mkApp2 (mkConst ``ProjectTest.Sibling.byte) (mkRawNatLit off) (toExpr tag.toUInt8))
    forallTelescope (← inferType head) fun fields _ => do
      mkLambdaFVars fields (← k (mkAppN head fields) ⟨read.slot, tag, step⟩)

private def slot? : CtorFieldInfo → Option Slot
  | .object i _ => some (.child i)
  | .scalar 1 off _ => some (.byte off)
  | _ => none

/-- Split only source fields that have a requested runtime slot. Carry the
partial application so later binder types see the preceding choices. -/
private partial def fields (layout : CtorLayout) (reads : List Read)
    (head : Expr) (i : Nat) (picked : Array Pick)
    (k : Expr → Array Pick → TermElabM Expr) : TermElabM Expr := do
  let .forallE n dom _ bi ← inferType head | return ← k head picked
  let next (v : Expr) (picks : Array Pick) :=
    fields layout reads (mkApp head v) (i + 1) picks k
  if let some slot := layout.fieldInfo[i]?.bind slot? then
    if let some read := reads.find? (·.slot == slot) then
      return ← splitField dom read fun v pick => next v (picked.push pick)
  withLocalDecl n bi dom fun v => do mkLambdaFVars #[v] (← next v picked)

/-- A transparent wrapper contributes no runtime projection. -/
partial def patterns (dom : Expr) (body : Code .impure)
    (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let type ← whnf dom
  let .const name levels := type.getAppFn | throwError "expected a constructor"
  if let some wrapper := (← hasTrivialStructure? name) <|> (← hasTrivialImpureStructure? name) then
    unless wrapper.fieldIdx == 0 do throwError "expected wrapper data first"
    let head := mkAppN (mkConst wrapper.ctorName levels) type.getAppArgs
    let .forallE _ inner _ _ ← inferType head | throwError "missing wrapper field"
    return ← patterns inner body fun x path => do
      let app := mkApp head x
      forallTelescope (← inferType app) fun proofs _ => do
        unless ← proofs.allM (fun p => do isProp (← inferType p)) do
          throwError "wrapper retains additional data"
        mkLambdaFVars proofs (← k (mkAppN app proofs) path)
  let some root := root? body | throwError "missing root"
  constructors type fun ctor tag head => do
    let (tested, layout, arm) ← match body with
      | .cases c => do
        let some arm := selectAlt? tag c.alts.toList | throwError "missing root alternative"
        pure (true, ← TagCases.layout c ctor tag, arm)
      | _ => do
        unless (← getConstInfoInduct name).ctors.length == 1 do
          throwError "expected a structure without a root test"
        pure (false, ← getCtorLayout ctor, body)
    let some reads := collect root arm | throwError "expected a field test"
    fields layout reads head 0 #[] fun value picked => do
      let info := infoExpr layout.ctorInfo
      let steps ← selected root picked arm
      if steps.isEmpty then return ← k value (mkApp (mkConst ``ProjectTest.Path.last) info)
      let list ← mkListLit (mkConst ``ProjectTest.Sibling) steps
      k value (mkApp3 (mkConst ``ProjectTest.Path.siblings) (toExpr tested) info list)

end CertiLean.Tactic.Certify.SiblingTests
