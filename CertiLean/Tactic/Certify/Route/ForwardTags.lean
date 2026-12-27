/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ForwardRoots
public import CertiLean.Tactic.Certify.Route.EntryTags

import all Lean.Compiler.LCNF.Basic

/-! # The first switch of a forwarded call -/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.Simulation.Concrete.Heap

/-- Every source variable forwarded to the discriminant comes from an
object parameter of the wrapper. -/
def forwardsObject (ps targets : List (Param .impure)) (args : Array (Arg .impure))
    (x : FVarId) : Bool :=
  (targets.zip args.toList).all fun (p, a) =>
    !(p.fvarId == x) || match a with
      | .erased => true
      | .fvar y => ps.any fun q => q.fvarId == y && Direct.isObjectType q.type

/-- Read back the object through the actual binding and argument permutation. -/
theorem forwardsObject.read {prim : CertiLean.Runtime.Primitives} {ps targets args x}
    {s b : CertiLean.Runtime.State} {values vs : List CertiLean.Runtime.Value} {p v}
    (checked : forwardsObject ps targets args x = true)
    (nd : (ps.map fun p => p.fvarId.name).Nodup)
    (typed : ParametersTyped ps values)
    (bind : bindParams (CertiLean.Runtime.model prim) ps values (Source.Model.enter s) = some b)
    (ev : EvalArgs (CertiLean.Runtime.model prim) b args.toList vs)
    (pair : (p, v) ∈ targets.zip vs) (same : (p.fvarId == x) = true) :
    v.IsObject := by
  obtain ⟨a, z, read⟩ := ev.exists_arg_of_mem_zip pair
  have ok := List.all_eq_true.mp checked (p, a) z
  cases a with
  | type _ h => cases h
  | erased => rw [read.erased_value]; trivial
  | fvar y =>
    simp only [same, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at ok
    obtain ⟨q, mem, eq, obj⟩ := ok
    obtain ⟨w, found, object⟩ := EntrySwitch.boundObject typed mem obj
    have lookup := bindParams_read_of_mem_zip nd bind found
    have here : b.read y = some v := read.fvar_read
    rw [eq, here] at lookup
    cases Option.some.inj lookup
    exact object

/-- A switched object needs constructor spines only below its root. -/
def Below (is : List Nat) (s : CertiLean.Runtime.State) (v : CertiLean.Runtime.Value) : Prop :=
  ∀ a o vs us bs, v = .heap a → s.heap a = some o →
    o.payload = .constructor vs us bs →
    ∀ i ∈ is, ∀ w, vs[i]? = some w → SpineConstructors is s w

/-- The root tag completes the spine. -/
theorem Below.complete {is s v} (rest : Below is s v) (tag : ObjectTagDiscriminant s v) :
    SpineConstructors is s v := by
  cases tag with
  | tagged n fits => exact .tagged n fits
  | heap a o found vs us bs ctor =>
    exact .heap a o found vs us bs ctor (rest a o vs us bs rfl found ctor)

/-- All other paths keep the ordinary field invariant. -/
def LaterSpines (x : FVarId) (ps : List (Param .impure)) (spines : List (FVarId × List Nat))
    (s : CertiLean.Runtime.State) (_ vs : List CertiLean.Runtime.Value) : Prop :=
  ∀ p v, (p, v) ∈ ps.zip vs → ∀ is, (p.fvarId, is) ∈ spines →
    if p.fvarId == x then Below is s v else SpineConstructors is s v

/-- Every earlier call, including the type-table case, satisfies the reduced spine check. -/
theorem LaterSpines.ofSpines {x ps spines s args vs}
    (full : ParametersSpines spines s ps vs) : LaterSpines x ps spines s args vs := by
  intro p v pair is tracked
  have path := full p v pair is tracked
  split
  · cases path with
    | tagged => intro _ _ _ _ _ eq; cases eq
    | heap a o found vs us bs ctor children =>
      intro _ _ _ _ _ eq h hp
      cases eq
      cases Option.some.inj (h.symm.trans found)
      cases hp.symm.trans ctor
      exact children
  · exact path

/-- Invert the forwarding call and the first switch of the callee. Its
chosen constructor determines the tag before any recursive calls. -/
theorem ClosureWrapperRootsRefines.firstTag {program runtime ids globals input member args code
    keep spines closures applyClosure}
    (runs : ClosureWrapperRootsRefines .done program runtime ids globals input member args code
      keep spines closures applyClosure)
    (ready : member.LineCalleeReady)
    (d : LetDecl .impure) (k : Code .impure) (cs : Cases .impure)
    (shape : input.code = .let d k) (target : d.value = .fap member.declaration.name args)
    (nd : (input.declaration.params.toList.map fun p => p.fvarId.name).Nodup)
    (obj : forwardsObject input.declaration.params.toList member.declaration.params.toList
      args cs.discr = true)
    (first : member.code = .cases cs) (explicit : EntrySwitch.ordinary cs.alts.toList = true) :
    ClosureWrapperRootsUnder .done program runtime ids globals input member args code keep closures
      applyClosure (LaterSpines cs.discr member.declaration.params.toList spines) := by
  intro arguments s b result last vs typed bind read rest exec a m roots
  refine runs arguments s b result last vs typed bind read ?_ exec a m roots
  intro p v pair is tracked
  have path := rest p v pair is tracked
  split at path
  case isFalse => exact path
  rename_i same
  apply path.complete
  rw [shape] at exec
  obtain ⟨_, _, ev, _⟩ := (Exec.let_iff _ _ _ _ _ _).mp exec
  rw [target] at ev
  obtain ⟨_, evaluated, call⟩ := Source.evalLet_fap_inv ev
  cases Option.some.inj ((Source.Readback.evalArgs?_of_evalArgs evaluated).symm.trans read)
  have object := forwardsObject.read obj nd typed bind evaluated pair same
  rcases Source.closedCall_cases call with prim |
    ⟨decl, mem, _, body, value, entry, _, bound, run, _⟩
  · exact (ready.notExtern (Source.Model.Prim.mem_primNames prim)).elim
  obtain rfl : decl = member.declaration := List.mem_singleton.mp mem
  cases value.symm.trans ready.value
  rw [first] at run
  have lookup := bindParams_read_of_mem_zip ready.parametersNodup bound pair
  rw [beq_iff_eq.mp same] at lookup
  rcases cs with ⟨ty, resultTy, x, ⟨alts⟩⟩
  obtain ⟨t, body, tag, hit⟩ := tagSelected_of_exec
    (primitives := (Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals
      [member.declaration]) run lookup
  have eq : entry.heap = s.heap :=
    (Runtime.State.heap_next_of_bindParams (state := Source.Model.enter b) bound).1.trans
      (Runtime.State.heap_next_of_bindParams (state := Source.Model.enter s) bind).1
  have here : v.caseTag? s = some t := by
    cases v <;> simpa only [Runtime.Value.caseTag?, eq] using tag
  exact ObjectTagDiscriminant.of_caseTag (roots.entry.ready ids).1.sourceWellFormed object
    here (EntrySwitch.selected explicit hit)

/-- When no other field is tracked the switch discharges the entire check. -/
theorem LaterSpines.empty {x ps spines s args vs}
    (single : (spines : List (FVarId × List Nat)).all
      (fun (y, is) => y == x && is.isEmpty) = true) :
    LaterSpines x ps spines s args vs := by
  intro p v pair is tracked
  have h := List.all_eq_true.mp single _ tracked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  simp [h.1, h.2, Below]

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
    {input member : Closing.Input} {args : Array (Arg .impure)} {code : Name → Value}
    {closures : Bool} {keep : Param .impure → Bool} {spines : List (FVarId × List Nat)}
    {x : FVarId}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- Recover the full spine claim, so its type-table corollary also applies. -/
theorem LaterSpines.full
    (runs : ClosureWrapperRootsUnder .done program runtime ids globals input member args code keep
      closures applyClosure (LaterSpines x member.declaration.params.toList spines)) :
    ClosureWrapperRootsRefines .done program runtime ids globals input member args code keep
      spines closures applyClosure :=
  fun _ _ _ _ _ _ typed bind read full => runs _ _ _ _ _ _ typed bind read (ofSpines full)

/-- On a single switched root there is no remaining argument premise. -/
theorem LaterSpines.all
    (runs : ClosureWrapperRootsUnder .done program runtime ids globals input member args code keep
      closures applyClosure (LaterSpines x member.declaration.params.toList spines))
    (single : spines.all (fun (y, is) => y == x && is.isEmpty) = true) :
    ForwardedRuns .done program runtime ids globals input member args code keep closures applyClosure :=
  fun _ _ _ _ _ _ typed bind read _ => runs _ _ _ _ _ _ typed bind read (empty single)

end CertiLean.EndToEnd
