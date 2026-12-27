/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Task.Core

/-!
# The three pure task wrappers in `lean.h`

Each calls the priority helper and then its scheduler entry, passing
`false` for the last argument. A shared proof handles both orderings of
the continuation and its predecessor.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

open ScalarClight (uint8Type uint32Type boolType)
open ObjectBody (object object_same var t1 t2 Called canonical_casts canonical_of_cast)
open CertiLean.Source.Model (Answer)
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The C name of the public inline wrapper. -/
def symbol (k : Start) : String := k.op.1.symbol

/-- Parameters in the two orders of `lean_task_bind` and `lean_task_map`. -/
def parameters : Start → List (Clight.Ident × Clight.CType)
  | .spawn => [(cName "c", object), (cName "prio", object)]
  | .link .bind =>
    [(cName "x", object), (cName "f", object), (cName "prio", object), (cName "sync", uint8Type)]
  | .link .map =>
    [(cName "f", object), (cName "t", object), (cName "prio", object), (cName "sync", uint8Type)]

/-- Expressions passed to the scheduler. Its prototype converts the byte
`sync` to a C boolean. -/
def submitted : Start → List Clight.Expr
  | .spawn => [var "c" object, .tempVariable t1 uint32Type, ScalarClight.zero]
  | .link .bind => [var "x" object, var "f" object, .tempVariable t1 uint32Type,
      var "sync" uint8Type, ScalarClight.zero]
  | .link .map => [var "f" object, var "t" object, .tempVariable t1 uint32Type,
      var "sync" uint8Type, ScalarClight.zero]

/-- Lean 4.37.0 `lean.h` lines 1626, 1631 and 1634. -/
def code (k : Start) : Code where
  symbol := k.symbol
  function := {
    returnType := object
    callingConvention := Clight.defaultCallingConvention
    parameters := k.parameters
    variables := []
    temporaries := [(t2, object), (t1, uint32Type)]
    body :=
      .sequence (Clight.Statement.makeSeq [
        (Called.mk t1 (cName Priority.code.symbol) Priority.code.function [var "prio" object]).statement,
        .call (some t2) (.variable (cName k.coreName)
          (.function k.coreTypes object Clight.defaultCallingConvention)) k.submitted])
        (.return (some (.tempVariable t2 object))) }
  callees := coldFunction k.core :: Priority.code.definitions
  contracts := k.core :: Priority.code.contracts
  dropped := k.op.1.dropped

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost book : MpzGhost}
  {k : Start} {w base : BlockAllocation} {m : Memory.State} {s t : CertiLean.Runtime.State}
  {work : Work SourceValue k} {target : Work Value k} {p r : SourceValue} {v : Value}

/-- The helper's entire call graph is part of the wrapper's code. -/
theorem priority_in (within : k.code.In program) : Priority.code.In program :=
  ⟨within.nodup, fun _ member => within.callee (.tail _ member), fun _ => nofun, fun _ => nofun⟩

/-- Related arguments identify the same submitted work and the same flag.
The erased type parameters never reach the wrapper. -/
theorem pair {vs : List Value}
    (related : w.ArgumentsRelation (work.arguments Work.flag p) vs) :
    ∃ (target : Work Value k) (v : Value), vs = target.arguments Work.bit v ∧
      Work.Related w work target ∧ w.ValueRelation p v := by
  cases work with
  | spawn c =>
    cases related with
    | cons first tail =>
      cases tail with
      | cons second tail =>
        cases tail
        exact ⟨.spawn _, _, rfl, .spawn first, second⟩
  | link x y sync =>
    cases related with
    | cons first tail =>
      cases tail with
      | cons second tail =>
        cases tail with
        | cons third tail =>
          cases tail with
          | @cons _ word _ _ fourth tail =>
            cases tail
            have flag : word = Work.bit sync := by
              apply fourth.representation.target_unique
              cases sync <;> exact EndToEnd.valueRelation_scalarValue _ _
            subst word
            exact ⟨.link _ _ sync, _, rfl, .link first second, third⟩

/-- What the parameters of the wrapper contribute to the two calls. -/
structure Inputs (program : CheckedProgram) (runtime : Runtime.Interface)
    (target : Work Value k) (v : Value) : Prop where
  casts : ParametersCasted (clightModel program runtime) k.parameters (target.arguments Work.bit v)
  priority : ∀ m temps, HasValues program runtime m
    (declaredParameterValue? k.parameters (target.arguments Work.bit v)) temps
    [var "prio" object] [object] [v]
  pass : ∀ m (temps : TempEnvironment (clightModel program runtime)) n, HasValues program runtime m
    (declaredParameterValue? k.parameters (target.arguments Work.bit v))
    (temps.set t1 (.int n)) k.submitted k.coreTypes (target.coreArgs n)

/-- The wrapper parameters keep their values across the priority call.
Only the scheduler's boolean parameter needs a conversion. -/
theorem inputs (casts : ArgumentsCasted program runtime m (k.parameters.map Prod.snd)
    (target.arguments Work.bit v)) : Inputs program runtime target v := by
  cases target with
  | spawn c =>
    cases casts with
    | cons first tail =>
      cases tail with
      | cons second _ =>
        have cc := canonical_of_cast first
        have cp := canonical_of_cast second
        exact ⟨⟨canonical_casts cc, canonical_casts cp, trivial⟩,
          fun _ _ => .cons (.second (by decide +kernel) object_same) (canonical_casts cp) .nil,
          fun _ _ _ => .cons (.first object_same) (canonical_casts cc) <|
            .cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
            .cons (.int 0 _) (fun _ => rfl) .nil⟩
  | @link kind x y sync =>
    cases kind <;>
      cases casts with
      | cons first tail =>
        cases tail with
        | cons second tail =>
          cases tail with
          | cons third _ =>
            have cx := canonical_of_cast first
            have cy := canonical_of_cast second
            have cp := canonical_of_cast third
            exact ⟨⟨canonical_casts cx, canonical_casts cy, canonical_casts cp,
                fun _ => by cases sync <;> rfl, trivial⟩,
              fun _ _ => .cons (.third (by decide +kernel) (by decide +kernel) object_same)
                (canonical_casts cp) .nil,
              fun _ _ _ => .cons (.first object_same) (canonical_casts cx) <|
                .cons (.second (by decide +kernel) object_same) (canonical_casts cy) <|
                .cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) <|
                .cons (.named rfl) (fun _ => by cases sync <;> rfl) <|
                .cons (.int 0 _) (fun _ => rfl) .nil⟩

/-- Execute both calls under the wrapper's own frame, preserving that
frame while consuming the priority and allocating the new task. -/
theorem returns {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {codes : Lean.Name → Value} {n : Nat} {u shared : CertiLean.Runtime.State}
    [book.headed.Route base] (framed : book.Framed)
    (within : k.code.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf k.code.contracts runtime ghost)
    (relation : AllocationStateRelation ids reserved w s m) (held : Held codes book base w s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (related : Work.Related w work target) (priority : w.ValueRelation p v)
    (arguments : Inputs program runtime target v) (ready : work.ready s)
    (nat : (Answer.natural n).At s p)
    (release : CertiLean.Runtime.SynchronousRelease [p] s [] u)
    (share : CertiLean.Runtime.ShareRun u work.objects shared)
    (eq : (Answer.task false).run [] shared = (t, r)) :
    ∃ result out later, StepsTo (Held codes book base) ids reserved w m later t out ∧
      later.ValueRelation r result ∧
      CallReturns program runtime k.code.function (target.arguments Work.bit v) m out result := by
  have priorityCall : CallTarget program k.code.function (cName Priority.code.symbol)
      Priority.code.function :=
    ⟨within.nodup, within.callee (.tail _ (.head _)), by rcases k with _ | (_ | _) <;> decide +kernel⟩
  have coreCall : ExternalTarget program k.code.function (cName k.coreName) k.core.external
      k.coreTypes object Clight.defaultCallingConvention :=
    ⟨within.nodup, within.callee (.head _), by rcases k with _ | (_ | _) <;> decide +kernel⟩
  refine CallFrame.run (post := fun later v => later.ValueRelation r v)
    (jumps framed) relation held valid (by rcases k with _ | (_ | _) <;> decide +kernel)
    (by rcases k with _ | (_ | _) <;> rfl)
    (by cases target with
        | spawn => rfl
        | @link kind => cases kind <;> rfl) arguments.casts ?_
  intro locals temps inner start Q ext rel tied live done
  obtain ⟨middle, next, consumed, converted⟩ := Priority.run (priority_in within) layer
    (contracts.mono (fun _ member => .tail _ member)) (jumps framed)
    (RouteTie.releasesObjects framed rfl) rel tied live (.transport ext priority) nat release
  obtain ⟨b, after, later, submitted, pointer, ran⟩ := call (n := n) framed contracts (.head _)
    consumed.relation consumed.tied (fun b h => consumed.frame.validBlock (live b h))
    (.transport (ext.trans consumed.extension) related)
    (Work.ready_release ready nat release) share eq
  exact .sequence <| .sequence <| .sequence <| .next <|
    .call priorityCall (arguments.priority inner temps inner (.refl _))
      (CallFrame.outside consumed.frame) converted <| .next <|
    .external coreCall (arguments.pass middle temps _ middle (.refl _))
      (CallFrame.outside submitted.frame) ran <| .next <|
    .return rfl rfl (done _ _ ⟨_, consumed.trans submitted, pointer⟩)

/-- Every registered step on this branch is a call of the inline wrapper.
The same code map and heap representation persist into the resulting state. -/
theorem run {ids : ProjectionHeaderClight.Identifiers} {entry : BlockAllocation}
    {vs : List SourceValue} (within : k.code.In program)
    (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf k.code.contracts runtime ghost)
    (step : k.step vs s t r) :
    ClightCallRunAt (tied ghost entry) program runtime ids k.code.function (fun _ => True)
      (presentBy k.code.dropped vs) s t r := by
  intro reserved w m args caller locals temps continuation temp relation held valid related casts
  obtain ⟨counts, codes, book, base, framed, route, layout⟩ := held
  obtain ⟨work, p, n, u, shared, params, ready, nat, release, share, eq⟩ := effect step
  change w.ArgumentsRelation (presentBy k.op.1.dropped vs) args at related
  rw [params] at related
  obtain ⟨target, v, rfl, paired, priority⟩ := pair related
  obtain ⟨result, out, later, steps, value, returned⟩ :=
    returns (codes := codes) (base := base) framed within layer contracts relation
      ⟨counts, layout⟩ valid paired priority (inputs casts) ready nat release share eq
  obtain ⟨traces, ran⟩ := returned caller temp locals temps continuation
  exact ⟨result, out, later, traces, ran, steps.extension, steps.frame, steps.relation,
    ⟨steps.tied.1, codes, book, base, framed, route, steps.tied.2⟩, value, trivial⟩

end Task.Start
end CertiLean.Tactic.Header.Inline
