/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Assumed

/-!
# What a function takes from its caller

The memories of a claim without premises may hold no object of a caller, or no array of one. Such a
claim says nothing of a call with such an argument, so the report has to know what the function
takes (`takenBy`): an array or a string, another object of the heap, or numbers and scalars only. For
an object it also says whether a value of a type variable or a function value is among them, whose
type does not say what it holds.
These are definitions of the report; no theorem is stated here.
-/

namespace CertiLeanCertify

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.Tactic.Certify

/-- What a function takes, by what a memory must hold for a call of it. -/
inductive Takes where
  /-- Numbers and scalars at most: a `Nat` or an `Int` is an object only when it is big. -/
  | numbers
  /-- A constructor object, a closure or a value of a type variable, and nothing that the types show
  to be of the next case. With `hidden` a value of a type variable or a function value is among
  them, itself or in a field, and it can hold an object of the next case (`Assumed.Holds.hidden`):
  a list of arrays at a type variable, or a closure with an array among its arguments. -/
  | objects (hidden : Bool)
  /-- A string, an array, a thunk, a task or a mutable reference, itself or in a field of an
  argument, or certify cannot tell (`Assumed.Holds.something`). -/
  | arrays
  deriving BEq, Repr, Inhabited

/-- Whether an argument of the compiled function `function` can be an object of the heap that is no
number: a parameter of its C function is a pointer to an object, or to an object or a boxed scalar
(`getImpureSignature?`), and the compiler does not represent its type as `Nat` or `Int`, borrowed or
not (`getOtherDeclMonoType`). A constant has no parameter, whatever its type. `true` when the
signature or the type cannot be read, so that no claim is reported as one about such arguments for
want of an answer. -/
def takesObjects (function : Name) : MetaM Bool :=
  attemptOr found fun _ => return true
where
  /-- The answer from the signature and the type. -/
  found : MetaM Bool := do
    let some signature ← getImpureSignature? function | return true
    let types := domains (← getOtherDeclMonoType function)
    return signature.params.zipIdx.any fun (parameter, index) =>
      (parameter.type == ImpureType.object || parameter.type == ImpureType.tobject) &&
        !(types[index]?.bind (·.consumeMData.getAppFn.constName?)).any
          Assumed.numberTypes.contains
  /-- The types of the arguments of a function of the type `type`. That of a borrowed argument is
  in a metadata node. -/
  domains (type : Expr) : List Expr :=
    match type with
    | .forallE _ domain body _ => domain :: domains body
    | _ => []

/-- What the function `function` takes. -/
def takenBy (function : Name) : MetaM Takes := do
  let held ← Assumed.takes Assumed.unreachedTypes function
  if held == .something then return .arrays
  return if ← takesObjects function then .objects (held == .hidden) else .numbers

/-- Split a parameter on every constructor before checking the later
argument types. For the inline graph use the established enum check.
For extended graphs also split lists of types, as in a state predicate.
Check the prefix, fields and suffix together in each branch, rejecting any
remaining unresolved dependencies, including recursive occurrences. -/
private def splitGraphArguments (function : Name) (extended : Bool) : MetaM Bool := do
  let some info := (← getEnv).find? function | return false
  attemptOr (withTransparency .all do
    forallTelescopeReducing info.type fun params result => do
      for param in params, i in [:params.size] do
        let domain ← whnf (← inferType param)
        let .const name levels := domain.getAppFn | continue
        if extended then
          unless domain.isAppOfArity ``List 1 && domain.appArg!.isSort do continue
        else
          unless domain.isConst && (← isEnumType name) do continue
        let .inductInfo ind ← getConstInfo name | continue
        let later := params.extract (i + 1) params.size
        unless ← later.anyM (fun p => do return (← inferType p).containsFVar param.fvarId!) do
          continue
        let tail ← mkForallFVars later result
        return ← ind.ctors.allM fun ctor => do
          let head := mkAppN (.const ctor levels) domain.getAppArgs
          forallTelescopeReducing (← inferType head) fun fields _ => do
            let binders := params.extract 0 (i + 1) ++ fields
            let type ← mkForallFVars binders (tail.replaceFVar param (mkAppN head fields))
            let check := if extended then Assumed.graphTask else Assumed.holds [``Task]
            let (found, _) ← (forallTelescopeReducing type fun args _ =>
              args.anyM fun arg => do check (← inferType arg) :
                StateT Assumed.Search MetaM Bool).run {}
            return !found
      return false) fun _ => return false

/-- A plain graph accepts no task or unresolved argument search. A dependent
enum parameter may reduce a previously unknown argument in every branch. -/
def graphArguments (function : Name) : MetaM Bool := do
  if (← Assumed.takes [``Task] function) != .something then return true
  splitGraphArguments function false

/-- The extra opaque layouts of HeapGraph.Extended allow inputs hidden
behind a packaged type, including tasks. Still refuse visible Task parameters,
unresolved dependencies, exceeded search limits and unknown declarations. -/
def extendedGraphArguments (function : Name) : MetaM Bool := do
  if (← Assumed.graphTasks function) != .something then return true
  if ← splitGraphArguments function false then return true
  splitGraphArguments function true

end CertiLeanCertify
