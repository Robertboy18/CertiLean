/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import Lean.Compiler.LCNF.ToImpureType
public import CertiLean.EndToEnd.Evaluation.Cached.Static
public import CertiLean.EndToEnd.Evaluation.Cached.Tagged

/-! # Build object readers from the result type of a constant -/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta CertiLean.EndToEnd CertiLean.EndToEnd.Cached

open Lean.Compiler.LCNF

/-- Generate a reader from the compiler's layout. Read nondependent
object fields and a Boolean at scalar offset zero. Unsupported branches
are left out, so encountering their tag rejects the read.
A repeated recursive head stops only the branch that needs it. -/
private def fromLayout? (child : Expr → MetaM (Option Expr)) (t : Expr) :
    MetaM (Option Expr) := do
  let .const n levels := t.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numIndices != 0 || info.isUnsafe then return none
  unless ← isDefEq (← inferType t) (mkSort .one) do return none
  let erased := (← hasTrivialStructure? n).isSome || (← hasTrivialImpureStructure? n).isSome
  let mut result := mkApp (mkConst ``noTag) t
  let mut added := false
  for name in info.ctors.reverse do
    let layout ← getCtorLayout name
    let ctor := mkAppN (mkConst name levels) t.getAppArgs
    let args ← forallTelescope (← inferType ctor) fun xs _ => do
      let fields ← xs.mapM inferType
      if fields.any (fun ty => xs.any fun x => ty.containsFVar x.fvarId!) then return none
      return some fields
    let some fields := args | continue
    if erased then
      let #[a] := fields | return none
      let some r ← child a | return none
      return some (← mkAppM ``wrap #[ctor, r])
    unless fields.size == layout.fieldInfo.size do continue
    let mut branch ← mkAppM ``build #[ctor]
    let mut supported := true
    for field in layout.fieldInfo, ty in fields do
      match field with
      | .object slot _ =>
        let some reader ← child ty | supported := false; break
        branch ← mkAppM ``withField #[branch, mkRawNatLit slot, reader]
      | .scalar 1 0 _ =>
        unless layout.ctorInfo.usize == 0 && ty.isConstOf ``Bool do
          supported := false
          break
        branch ← mkAppM ``withFlag #[branch, mkRawNatLit layout.ctorInfo.size]
      | _ => supported := false; break
    unless supported do continue
    result ← mkAppM ``onTag #[mkRawNatLit layout.ctorInfo.cidx, toExpr fields.isEmpty, branch, result]
    added := true
  return if added then some result else none

/-- Construct a decoder for an object position. Only reducible type aliases
are unfolded. The kernel still checks every field against the definition.
Remember recursive type heads along this path, including through arrays
and mutual recursion. A leaf of a recursive sum needs no recursive call.
When an element has no reader, the rejecting reader still lets an empty
collection through. Any attempt to read an element fails. -/
private partial def objectReader? (type : Expr) (fuel : Expr) (parents : List Name := []) : MetaM (Option Expr) := do
  let t ← withReducible (whnf type)
  match t.getAppFnArgs with
  | (``Lean.Name, #[]) => return some (mkApp (mkConst ``Cached.name) fuel)
  | (``Lean.ParserDescr, #[]) => return some (mkApp (mkConst ``Cached.parser) fuel)
  | (``Lean.Syntax, #[]) => return some (mkApp (mkConst ``syntaxValue) fuel)
  | (``String, #[]) => return some (mkConst ``text)
  | (``Nat, #[]) => return some (mkConst ``nat)
  | (``List, #[a]) =>
    let read := (← objectReader? a fuel parents).getD (mkApp (mkConst ``noTag) a)
    return some (← mkAppM ``Cached.list #[read, fuel])
  | (``Array, #[a]) =>
    let read := (← objectReader? a fuel parents).getD (mkApp (mkConst ``noTag) a)
    return some (← mkAppM ``readArray #[read])
  | (n, _) =>
    if n == ``Char || n == ``UInt8 || n == ``UInt16 || n == ``UInt32 then
      return some (← mkAppM ``immediate #[mkConst (n ++ `ofNat), mkConst (n ++ `toNat)])
    if parents.contains n then return none
    let some (.inductInfo info) := (← getEnv).find? n | return none
    let parents := if info.isRec then n :: parents else parents
    fromLayout? (objectReader? · fuel parents) t

/-- Build a reader for a result type. The caller must check the decoded
graph against its source, at each branch of a switch when necessary. -/
def typeDecoder? (type : Expr) : MetaM (Option Expr) := do
  let some (some reader) ← observing? (objectReader? type (mkRawNatLit 512)) | return none
  return some (mkApp reader (← mkListLit (mkConst ``Edge) []))

/-- Specialize a reader to a closed, safe declaration. -/
def objectDecoder? (info : ConstantInfo) : MetaM (Option Expr) := do
  unless info.levelParams.isEmpty && !info.isUnsafe do return none
  typeDecoder? info.type

/-- Select a decoder only when the literal static graph already computes
to the definition in the kernel. A failed match leaves refinement intact. -/
def groundDecoder? (x : Name) (graph : Expr) : MetaM (Option Expr) := do
  let some decode ← objectDecoder? (← getConstInfo x) | return none
  let result ← mkAppM ``Decoder.run #[decode, mkApp (mkConst ``groundView) graph]
  let answer ← mkAppM ``Option.some #[mkConst x]
  if let .ok true := Kernel.isDefEq (← getEnv) {} result answer then return some decode
  return none

end CertiLean.Tactic.Certify
