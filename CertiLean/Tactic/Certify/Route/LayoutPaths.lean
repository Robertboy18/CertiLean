/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ReachedPaths
public import CertiLean.EndToEnd.Closing.Closure.StraightPaths
public import CertiLean.Tactic.Certify.Route.EntryTags

/-! # Calls on all fitting argument layouts, including arbitrary unvisited subtrees -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {code : Name → Value}
    {keep : Param .impure → Bool} {spines : List (FVarId × List Nat)}

/-- Every original claim, plus the reached runs without any constraint
on the argument spines or discriminants. In particular the caller may
supply any fitting layout or any reached root frame. -/
def LayoutPaths (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesRootsRefines program runtime projectionIds globals P function
    declaration body code keep tagged shared spines room closures applyClosure ∧
  ∀ arguments state entry result last,
    ParametersTyped declaration.params.toList arguments →
    bindParams
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      declaration.params.toList arguments (Source.Model.enter state) = some entry →
    Exec
      (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
      .empty entry body (.returned result last) →
    let values := nonvoidEntries declaration.params.toList arguments
    let kept := keptArguments keep declaration.params.toList arguments
    let post := Source.Model.leave state last
    let run := ClosureReachedRun program runtime projectionIds code function
      (GeneratedValueType · declaration.type) values state post result
    (CertiLean.Runtime.ArgumentsReady kept state closures → run) ∧
    ClosureRootsRun program runtime projectionIds code closures function
      (GeneratedValueType · declaration.type) values kept state post result ∧
    ∀ trees, (∀ tree ∈ trees, CertiLean.Runtime.ArgumentTree.Fits closures tree) →
      InitialLayout program trees state kept → run

/-- The old proof supplies the claims outside reached heaps. On reached
heaps use entry ownership and recover the tags from source execution. -/
theorem LayoutPaths.checked {runtime ids globals P function declaration body tagged applyClosure}
    (old : ModuleEntryClosureSpinesRootsRefines program runtime ids globals P function
      declaration body code keep tagged (fun _ => false) spines 0 true applyClosure)
    (runs : ModulePathRuns true program runtime ids globals P function declaration body code
      keep tagged (fun _ => false) spines 0 true applyClosure)
    (nd : (declaration.params.toList.map fun p => p.fvarId.name).Nodup)
    (kept : pathsKept keep spines declaration.params.toList = true)
    (test : usedTags body tagged declaration.params.toList = true) :
    LayoutPaths program runtime ids globals P function declaration body code keep tagged
      (fun _ => false) spines 0 true applyClosure := by
  refine ⟨old, ?_⟩
  intro args s entry result last typed bind run
  have good : CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList args)
      s true →
      ClosureReachedRun program runtime ids code function (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList args) s (Source.Model.leave s last) result := by
    intro ready a m vs reached
    have tags := usedTags.tags test nd (reached.ready ids).1.sourceWellFormed typed bind run
    exact ClosureReachedRun.of_callRun
      (runs args s entry result last ready (reached.countsFit (by decide)) tags
        (by simp [keptArguments_false typed, CertiLean.Runtime.SharedValues])
        (reached.paths ready kept) typed bind run) a m vs reached
  exact ⟨good, .of_ready good, fun _ fits layout => good (layout.argumentsReady fits)⟩

end CertiLean.EndToEnd
