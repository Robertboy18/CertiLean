/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.EndToEnd.Closing.Route.OrderedBuilder
import CertiLean.Simulation.RefCount.RunWithin

/-! # Closure applications outside the executed path of an initializer

A source replay that never applies a closure stays valid when the
initializer is certified with the full closure semantics. Its caller
may initialize a branch without justifying callbacks on other paths.
-/

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.EmitC.Simulation

section
open CertiLean.Runtime

/-- The unrestricted value predicate includes tags, scalars and all addresses. -/
private theorem anyValue (x : CertiLean.Runtime.Value) : x.In (fun _ => True) := by
  cases x <;> exact True.intro

/-- With all names and addresses available, no reachability assumption is needed. -/
private theorem anyState (s : CertiLean.Runtime.State) : s.Within (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => ⟨fun v _ => anyValue v, fun _ _ _ _ => trivial⟩,
    fun _ _ _ => anyValue _⟩

/-- An execution that used no callback is still an execution after adding
closure operations, including inside the bodies of local callees. -/
private theorem replayWith {p : Primitives}
    (none : ∀ ⦃c args s t v⦄, p.applyClosure c args s t v → False)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      State → State → CertiLean.Runtime.Value → Prop)
    (globals : GlobalInfo) (P : List (Decl .impure)) :
    (p.closeCallsAt globals P).StepsWithin
      ((p.withApplyClosure applyClosure).closeCallsAt globals P) (fun _ => True) (fun _ => True) := by
  apply Primitives.StepsWithin.closeCallsAt _ _ (fun _ _ => trivial)
  exact {
    byteOrder := rfl
    smallTags := rfl
    literal := fun step _ => ⟨step, anyState _, anyValue _⟩
    call := fun step _ _ => ⟨step, anyState _, anyValue _⟩
    partialApply := fun step _ _ _ => ⟨step, anyState _, anyValue _⟩
    applyClosure := fun step => False.elim (none step)
    reset := fun step _ _ => ⟨step, anyState _, anyValue _⟩
    reuse := fun step _ _ _ => ⟨step, anyState _, anyValue _⟩
    box := fun step _ _ => ⟨step, anyState _, anyValue _⟩
    unbox := fun step _ _ => ⟨step, anyState _, anyValue _⟩
    decrement := fun step _ => ⟨step, anyState _⟩
    delete := fun step _ => ⟨step, anyState _⟩ }

end

variable {codes : Name → Value} {globals : GlobalInfo} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {fn : Clight.Function} {decl : Decl .impure} {body : Code .impure}
    {members : List Closing.Input} {statics : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {values : Name → SourceValue}
    {externs : Source.Model.Externs} {small : Bool}

/-- Restrict the closure theorem to the checked source runs that use no
applications, including recursive local calls with unreachable applications.
The foreign-call relation is empty and discharges its own premise. -/
theorem withoutApplications {context : Direct.Context} {built : List Name}
    (checked : RouteClosuresModuleCallRefines need base program context ids members statics cells
      values globals built P fn decl body externs small)
    (points : CodePointers program context codes) :
    RouteWarmModuleCallRefinesAt codes globals need (nestedRouteBase program base 1)
      ((Source.Model.routePrims externs small).withWarmCells (Closing.tablesStored statics cells values))
      (Closing.TablesWarm members program.input statics cells values) program ids P fn decl body := by
  let warm := Closing.TablesWarm members program.input statics cells values
  let empty : Nat → SourceCalls := fun _ _ _ _ _ _ => False
  let p := (Source.Model.routePrims externs small).withWarmCells
    (Closing.tablesStored statics cells values)
  let call := MatchedApplyClosure (gradedCalls p globals P built empty 0)
  have noCall : ∀ ⦃c args s t v⦄, p.applyClosure c args s t v → False := by
    cases externs <;> exact fun _ _ _ _ _ step => step
  have full := checked codes points warm (Closing.tablesWarm_transport _ _ _ _ _)
    (Closing.tablesWarm_mono _ _ _ _ _) (fun _ _ _ h => h) empty 0
    (fun _ _ => RouteForeignClosuresAt.none _)
  intro w heap args state start result last typed bind source
  have steps := replayWith noCall call globals P
  have converted := source.within steps (fun _ _ => trivial)
    (JoinEnv.papsIn_empty _) (anyState _)
  apply full w heap args state start result last typed
  · exact (CertiLean.Runtime.bindParams_within (q := (p.withApplyClosure call).closeCallsAt globals P)
      bind (anyState _) (fun v _ => anyValue v)).1
  · exact converted.1

/-- Ordinary initializer calls also run over the extended closure runtime.
The extension keeps the original trace, result and final memory. -/
theorem oneLayer {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (checked : RouteWarmModuleCallRefinesAt codes globals need base primitives warm
      program ids P fn decl body) :
    RouteWarmModuleCallRefinesAt codes globals need (nestedRouteBase program base 1)
      primitives warm program ids P fn decl body := by
  intro w heap args state start result last typed bind source reserved allocation memory
    arguments caller locals temps continuation tmp related held valid placed argsOk casted
  let ghost := (MpzGhost.withMalloc w heap).headed
  let old := base ghost
  let rt := nestedRouteBase program base 1 ghost
  let link := clightGlobals program old program.input rt.externalCall
  obtain ⟨target, final, world, traces, steps, conditions⟩ :=
    checked w heap args state start result last typed bind source reserved allocation memory
      arguments caller locals temps (continuation.restrict link) tmp related held valid placed
      argsOk casted.transfer
  refine ⟨target, final, world, traces, ?_, conditions⟩
  rw [← ClightSemantics.Continuation.withGlobals_restrict (globals := link) continuation]
  exact Steps.ofRuntimeExtension (base := old) (externalCall := rt.externalCall)
    (fun h => Or.inl h) steps

end CertiLean.EndToEnd.CellBuilder
