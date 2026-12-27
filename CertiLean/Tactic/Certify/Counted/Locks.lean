/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Simulation.Concrete.Closure.Locks
public import CertiLean.Simulation.Concrete.Heap.TableKeeping
public import CertiLean.Tactic.Certify.Module

/-!
# The lock protocol of a certificate of the counted route

`Locks.add` adds the theorem `f.certified.locks` to the certificate of a function whose module takes locks: every run
of `f` over the source model of its claim keeps the lock protocol (`KeepsLocks`, `KeepsLocksDeep`). It adds nothing
when the check of the module fails (`keepsLocksCheck`), and then the report names the protocol as a condition on the
runs that the claim is about. The lists of functions that it passes to the check are found here, and the kernel
evaluates the check on them.
-/

public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

variable {externs : Source.Model.Externs} {smallTags : Bool} {stored : Name → Option CertiLean.Runtime.Value}
  {globals : GlobalInfo} {P : List (Decl .impure)} {loud paired built : List Name} {name : Name}

/-- A function of a module without closed terms and applications of closures keeps the lock protocol when the module
passes the check. -/
theorem routeKeepsLocks (checked : keepsLocksCheck P loud paired [] name = true) :
    KeepsLocks (Source.Model.routePrims externs smallTags) globals (fun _ _ _ _ _ => False) P name :=
  keepsLocks_of_check (Source.Model.routePrims_keepsInPlace externs smallTags) checked

/-- A function of a module that applies no closure keeps the lock protocol when the module passes the check, where the
calls of the closed terms return `stored`. -/
theorem routeKeepsLocks_stored (checked : keepsLocksCheck P loud paired [] name = true) :
    KeepsLocks ((Source.Model.routePrims externs smallTags).withWarmCells stored) globals
      (fun _ _ _ _ _ => False) P name :=
  keepsLocks_of_check ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells stored) checked

/-- A function of a module that applies closures keeps the lock protocol at every nesting depth when the module passes
the check, where the calls of the closed terms return `stored`. -/
theorem routeKeepsLocks_closures (checked : keepsLocksCheck P loud paired built name = true) :
    KeepsLocksDeep ((Source.Model.routePrims externs smallTags).withWarmCells stored) globals P built name :=
  keepsLocksDeep_of_check
    ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells stored) checked

end CertiLean.EndToEnd

namespace CertiLean.Tactic.Certify.Locks

open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (keepsLocksCheck)
open CertiLean.Runtime (lockAct? locksPaired lockJumps)

/-- Whether the body of `declaration` passes the check, as one that takes no lock when `quiet` holds. -/
private def passes (quiet : Bool) (loud paired : List Name) (declaration : Decl .impure) : Bool :=
  match declaration.value with
  | .code body =>
      let silent := fun name => !loud.contains name
      locksPaired quiet silent paired.contains (lockJumps silent paired.contains body none).eraseDups body
        none
  | .extern _ => true

/-- The functions of `P` that take or give back a lock, themselves or by a function of `P` that they call, with those
of `loud`. -/
partial def loudIn (P : List (Decl .impure)) (loud : List Name := []) : List Name :=
  let more := (P.filter fun declaration =>
    !loud.contains declaration.name && !passes true loud [] declaration).map (·.name)
  if more.isEmpty then loud else loudIn P (loud ++ more)

/-- The largest part of `paired` whose functions give back every lock that they take, themselves and by the functions
that they call. -/
partial def pairedIn (P : List (Decl .impure)) (loud paired : List Name) : List Name :=
  let fewer := paired.filter fun name =>
    P.all fun declaration => declaration.name != name || passes false loud paired declaration
  if fewer.length == paired.length then paired else pairedIn P loud fewer

/-- Whether a closure of `name` is one of a lock primitive, by its own name or that of its boxed version. -/
private def closesLock (name : Name) : Bool :=
  (lockAct? name).isSome || match name with
    | .str function "_boxed" => (lockAct? function).isSome
    | _ => false

/-- What the check of the module `P` needs for its first function: the name of this function and the lists `loud` and
`paired`. There is none when no function of the C file, whose declarations are `all`, calls a lock primitive, and when
the check fails. For a module that applies closures `closed` are the functions that it partially applies. There is no
list when one of these takes locks: the theorem is about closures that take none. -/
def lists? (all P : List (Decl .impure)) (closed : List Name) : Option (Name × List Name × List Name) := do
  guard (all.any (!passes true [] [] ·))
  let name := (← P.head?).name
  let loud := loudIn P
  let paired := pairedIn P loud (if loud.contains name then loud else name :: loud)
  guard (closed.all fun function => !closesLock function && !loud.contains function)
  guard (keepsLocksCheck P loud paired closed name)
  return (name, loud, paired)

/-- **Adds `ns.locks`**: every run of the first function of the module `declarationsE` over the source model of the
claim `ns.refines` keeps the lock protocol. `lists` is the result of `lists?`. The model has the switches `switches`
and the arities `globalsE` of the partial applications, and for a module with closed terms or closures the tables
`tables?` of these terms. For a module that applies closures `builtE?` are the functions of its own closures. -/
def add (hooks : Module.Hooks) (ns : Name) (lists : Name × List Name × List Name) (declarationsE : Expr)
    (switches : Array Expr) (tables? : Option (Array Expr)) (globalsE : Expr) (builtE? : Option Expr) :
    TermElabM Unit := do
  let (name, loud, paired) := lists
  let checked := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let known := #[declarationsE, toExpr loud, toExpr paired]
  let proof ← match tables? with
    | none =>
      pure (mkAppN (mkConst ``routeKeepsLocks) (switches ++ #[globalsE] ++ known ++ #[toExpr name, checked]))
    | some tables =>
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
      withLocalDeclD `value valueType fun value => do
        let stored := mkAppN (mkConst ``Closing.tablesStored) (tables ++ #[value])
        let (rule, built) := match builtE? with
          | none => (``routeKeepsLocks_stored, #[])
          | some builtE => (``routeKeepsLocks_closures, #[builtE])
        mkLambdaFVars #[value]
          (mkAppN (mkConst rule)
            (switches ++ #[stored, globalsE] ++ known ++ built ++ #[toExpr name, checked]))
  let closuresText := if builtE?.isSome then
      ", at every nesting depth of the applications of closures, when the closures that the module does not build \
        keep the locks (`KeepsLocksDeep`)"
    else " (`KeepsLocks`)"
  discard <| hooks.addTheorem (ns ++ `locks) (← instantiateMVars (← inferType proof)) proof
    s!"Every run of `{name}` over the source model of the claim `{ns ++ `refines}` keeps the lock protocol, from a \
      thread that holds none of the locks that the run takes itself: it takes no lock that it holds, gives back only \
      locks that it holds, and at its end holds what it held before{closuresText}."

end CertiLean.Tactic.Certify.Locks
