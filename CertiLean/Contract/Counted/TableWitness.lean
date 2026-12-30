/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Bindings
public import CertiLean.Contract.Counted.Family
public import CertiLean.Contract.Counted.MappedCall
public import CertiLean.Contract.Counted.Scope
public import CertiLean.Contract.Counted.LayoutSteps

/-!
# A counted body checker with an additional table

The ordinary route checks complete suffixes, including their tail calls,
joins and closure applications. Before those suffixes this checker accepts
additional standard externs and the steps used to select their arguments.
It checks every branch and requires the same counted tie everywhere.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

namespace CheckedTable

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives original : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails joins drops tags scalars closures : Bool} {excluded : List Name}
  {checked : List (Decl .impure)} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fieldReads : CertiLean.Runtime.DeleteReads}
  {Op : Type} {T : Source.Model.CallTable Op}

/-- A derivation tree for the prefix ending at ordinary checked suffixes. -/
inductive Witness (Op : Type) where
  | ordinary (suffix : RouteWitness)
  | call (op : Op) (next : Witness Op)
  | step (node : BodyWitness) (next : Witness Op)
  | family (next : Witness Op)
  | apply (next : Witness Op)
  | unbox (next : Witness Op)
  | cases (arms : List (Witness Op))
  | rc (next : Witness Op)
  | delete (next : Witness Op)
  | join (body : Witness Op) (next : RouteWitness)
  | pap (next : Witness Op)
  | projection (next : Witness Op)
  | branch (body next : Witness Op)
  | store (next : Witness Op)
  | fill (next : Witness Op)
  | fillJoin (reuse next : Witness Op)

namespace Witness

section

variable (bindings : Bindings Op) (T : Source.Model.CallTable Op)
  (profile : RouteProfile program runtime ids runtimeHeader (primitives.withTable T))
  (base : RouteProfile program runtime ids runtimeHeader original)
  (module : BodyModule program functions) (P : List (Decl .impure))
  (callee : JoinedCallee program runtime) (tails joins drops tags scalars closures : Bool)
  (excluded : List Name) (checked : List (Decl .impure))

mutual

/-- Check one witness against the original code. The continuation after
each let is the actual code that follows the call in this callee. -/
@[no_expose] def checkAt : Witness Op → List (FunDecl .impure) → Code .impure → Bool
  | .ordinary suffix, env, code =>
      suffix.check base module P callee tails joins drops tags scalars closures
        excluded checked env code
  | .call op next, env, .let d rest =>
      bindings.check T op callee P d rest profile.boxHeader.isSome && checkAt next env rest
  | .step node next, env, .let d rest =>
      (BodyFrame.letCheck base module P callee drops scalars excluded checked node d rest ||
        (RouteWitness.memberCheck base module P callee node d rest &&
          ContractLine.checkValue excluded checked d.value) ||
        BodyFrame.wordCheck profile callee drops scalars closures d rest ||
        ((d.value matches .isShared _) &&
          RouteWitness.nodeCheck base module P callee drops node (.let d RouteWitness.stop))) &&
        checkAt next env rest
  | .family next, env, .let d rest =>
      checkFamilyCall profile.tableCalls callee P d RouteWitness.stop &&
        !Direct.isTailCall callee.directContext (.let d rest) &&
        ContractLine.checkValue excluded checked d.value && checkAt next env rest
  | .pap next, env, .let d rest =>
      match d.value with
      | .pap .. =>
          closures && RouteWitness.nodeCheck base module P callee drops (.pap .leaf)
            (.let d RouteWitness.stop) && checkAt next env rest
      | _ => false
  | .projection next, env, .let d rest =>
      match d.value with
      | .sproj .. =>
          RouteWitness.plainCheck profile callee drops scalars closures (.let d rest) &&
            checkAt next env rest
      | _ => false
  | .apply next, env, .let d rest =>
      match d.value with
      | .fvar .. =>
          RouteWitness.plainCheck profile callee drops scalars closures (.let d rest) &&
            checkAt next env rest
      | _ => false
  | .unbox next, env, .let d rest =>
      match d.value with
      | .unbox _ =>
          RouteWitness.plainCheck profile callee drops scalars closures (.let d rest) &&
            checkAt next env rest
      | _ => false
  | .cases arms, env, .cases (.mk _ _ discr ⟨alts⟩) =>
      RouteWitness.casesCheck profile.objectTags callee tags profile.smallTags.isSome discr alts &&
        armsAt arms env alts
  | .rc next, env, .inc _ _ _ true rest => checkAt next env rest
  | .rc next, env, .inc object n test false rest =>
      RouteWitness.nodeCheck base module P callee drops (.rc .leaf)
        (.inc object n test false RouteWitness.stop) && checkAt next env rest
  | .rc next, env, .dec object n test persistent known rest =>
      !persistent && n == 1 &&
        (match known with
         | some count => RouteWitness.plainCheck profile callee drops scalars closures
             (.dec object 1 test false (some count) rest)
         | none => drops && RouteWitness.nodeCheck base module P callee drops (.rc .leaf)
             (.dec object 1 test false none RouteWitness.stop)) &&
        checkAt next env rest
  | .fill next, env, .let d rest =>
      match RouteWitness.fillNext? profile scalars d rest with
      | some suffix => checkAt next env suffix
      | none => false
  | .fillJoin again next, env, code =>
    match code with
    | .jp decl (.cases (.mk _ _ discr ⟨[reuse, fresh]⟩)) =>
      match RouteWitness.joinFill? decl fresh.getCode (RouteWitness.joinLoads profile drops)
          (scalars && profile.objectUnboxes.isSome) with
      | some suffix =>
          RouteWitness.joinCheck profile callee joins (JoinEnv.ofList env) decl discr reuse fresh &&
            checkAt again (decl :: env) reuse.getCode && checkAt next env suffix
      | none => false
    | _ => false
  | .store next, env, code =>
      match BodyFrame.storeNext? code with
      | some rest =>
          RouteWitness.plainCheck profile callee drops scalars closures code &&
            checkAt next env rest
      | none => false
  | .delete next, env, .del object rest =>
      RouteWitness.plainCheck profile callee drops scalars closures (.del object rest) &&
        checkAt next env rest
  | .branch body next, env, .jp decl rest =>
      joins && (JoinEnv.ofList env decl.fvarId).isNone && checkAt body env decl.value &&
        checkAt next (decl :: env) rest
  | .join body next, env, .jp decl rest =>
      joins && (JoinEnv.ofList env decl.fvarId).isNone && checkAt body env decl.value &&
        next.check base module P callee tails joins drops tags scalars closures
          excluded checked (decl :: env) rest
  | _, _, _ => false
  termination_by structural witness => witness

/-- Require a witness for every arm, in order. -/
@[no_expose] def armsAt : List (Witness Op) → List (FunDecl .impure) → List (Alt .impure) → Bool
  | [], _, [] => true
  | witness :: more, env, alt :: alts =>
      checkAt witness env alt.getCode && armsAt more env alts
  | _, _, _ => false
  termination_by structural witnesses => witnesses

end

/-- The root starts with no joins in scope. -/
def check (w : Witness Op) (code : Code .impure) : Bool :=
  checkAt bindings T profile base module P callee tails joins drops tags scalars closures
    excluded checked w [] code

/-- The arm list at the root uses the empty lexical environment. -/
def checkArms (arms : List (Witness Op)) (alts : List (Alt .impure)) : Bool :=
  armsAt bindings T profile base module P callee tails joins drops tags scalars closures
    excluded checked arms [] alts

end

variable {bindings : Bindings Op}
  {profile : RouteProfile program runtime ids runtimeHeader (primitives.withTable T)}
  {base : RouteProfile program runtime ids runtimeHeader original}
  {module : BodyModule program functions}
  {definitions : List (Clight.Ident × Clight.GlobDef)}
  {frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
    module.statics module.cells tails joins drops tags scalars closures excluded checked gives codes good}

/-- The proof needed for a table node, at every point in a checked body.
It can be supplied by disjoint bindings or by a covering operation. -/
def CallsIn (bindings : Bindings Op) (T : Source.Model.CallTable Op)
    (frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
      pointers cells tails joins drops tags scalars closures excluded checked gives codes good)
    (fieldReads : CertiLean.Runtime.DeleteReads) : Prop :=
  ∀ {op d next ambient box}, (box = true → Nonempty
      (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) →
    bindings.check T op callee P d next box = true →
    frame.Runs fieldReads next ambient → frame.Runs fieldReads (.let d next) ambient

mutual

/-- Every accepted body simulates the original impure code, under any
recursive call relation supplied by the counted module. -/
theorem checkAt_sound {ambient : JoinEnv}
    (rules : CallsIn bindings T frame fieldReads)
    (separate : BodyFrame.Separate profile)
    (same : primitives.withTable T =
      { original with call := (primitives.withTable T).call, applyClosure := primitives.applyClosure })
    (nodes : RouteWitness.Validates certified base module P callee tails drops (primitives.withTable T)) :
    ∀ witness env code, checkAt bindings T profile base module P callee tails joins drops tags scalars closures
        excluded checked witness env code = true →
      frame.Scope fieldReads (JoinEnv.ofList env) → JoinEnv.Extends ambient (JoinEnv.ofList env) →
      frame.Runs fieldReads code ambient
  | .ordinary suffix, env, code, valid, scope, growth => by
      rw [checkAt] at valid
      exact scope.ordinary growth (RouteWitness.check_sound_for same nodes suffix env code valid)
  | .call op next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt, Bool.and_eq_true] at valid
        refine rules ?_ valid.1 (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
        intro erased
        obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp erased
        exact header
      | _ => simp [checkAt] at valid
  | .step node next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt, Bool.and_eq_true] at valid
        have after : frame.Runs fieldReads rest ambient := checkAt_sound rules separate same nodes next env rest valid.2 scope growth
        rcases Bool.or_eq_true_iff.mp valid.1 with step | shared
        case inr =>
          obtain ⟨shape, node⟩ := Bool.and_eq_true_iff.mp shared
          split at shape
          · rename_i h
            exact BodyFrame.sharedStep (nodes rfl node) h after
          · cases shape
        rcases Bool.or_eq_true_iff.mp step with short | word
        case inr => exact BodyFrame.wordStep word after
        rcases Bool.or_eq_true_iff.mp short with ordinary | present
        · exact BodyFrame.letStep_for nodes ordinary after
        · obtain ⟨called, value⟩ := Bool.and_eq_true_iff.mp present
          exact BodyFrame.member called value after
      | _ => simp [checkAt] at valid
  | .family next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at valid
        obtain ⟨⟨⟨node, actual⟩, value⟩, accepted⟩ := valid
        exact BodyFrame.family separate node actual value (checkAt_sound rules separate same nodes next env rest accepted scope growth)
      | _ => simp [checkAt] at valid
  | .pap next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt] at valid
        split at valid
        · rename_i fn args shape
          simp only [Bool.and_eq_true] at valid
          obtain ⟨⟨allowed, node⟩, accepted⟩ := valid
          have continuation : frame.Runs fieldReads rest ambient :=
            checkAt_sound rules separate same nodes next env rest accepted scope growth
          obtain ⟨_, ⟨setting⟩, ⟨source⟩, arityFit, partialApply, objectResult, boxSetting⟩ :=
            (nodes rfl node).pap_inv frame.run.programInput frame.run.compatibility shape
          intro ready _ _ current _
          exact RouteStep.papWith (primitives := { primitives.withTable T with call := frame.R })
            (frame.closureNodes allowed) frame.safe frame.keeps setting source arityFit partialApply
            shape objectResult boxSetting (by decide) (continuation ready.letDecl_next current)
        · cases valid
      | _ => simp [checkAt] at valid
  | .apply next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt] at valid
        split at valid
        · rename_i fn args shape
          rw [Bool.and_eq_true] at valid
          exact BodyFrame.applyStep shape valid.1 (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
        · cases valid
      | _ => simp [checkAt] at valid
  | .projection next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt] at valid
        split at valid
        · rename_i _ _ _ shape
          rw [Bool.and_eq_true] at valid
          exact BodyFrame.projection shape valid.1 (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
        · cases valid
      | _ => simp [checkAt] at valid
  | .unbox next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt] at valid
        split at valid
        · rename_i value shape
          rw [Bool.and_eq_true] at valid
          exact BodyFrame.unbox shape valid.1 (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
        · cases valid
      | _ => simp [checkAt] at valid
  | .cases arms, env, code, valid, scope, growth => by
      cases code with
      | cases c =>
        obtain ⟨name, type, discr, ⟨alts⟩⟩ := c
        rw [checkAt, Bool.and_eq_true] at valid
        exact BodyFrame.casesStep valid.1 (armsAt_sound rules separate same nodes arms env alts valid.2 scope growth)
      | _ => simp [checkAt] at valid
  | .rc next, env, code, valid, scope, growth => by
      cases code with
      | inc object n test persistent rest =>
        cases persistent with
        | true =>
          rw [checkAt] at valid
          exact BodyFrame.persistentIncrement (checkAt_sound rules separate same nodes next env rest valid scope growth)
        | false =>
          rw [checkAt, Bool.and_eq_true] at valid
          exact BodyFrame.increment (nodes rfl valid.1)
            (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
      | dec object n test persistent known rest =>
        simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at valid
        obtain ⟨⟨⟨rfl, rfl⟩, ok⟩, tail⟩ := valid
        have after : frame.Runs fieldReads rest ambient :=
          checkAt_sound rules separate same nodes next env rest tail scope growth
        cases known with
        | some count => exact BodyFrame.decrementKnown ok after
        | none =>
          obtain ⟨on, node⟩ := Bool.and_eq_true_iff.mp ok
          exact BodyFrame.decrement on (nodes rfl node) after
      | _ => simp [checkAt] at valid
  | .fill next, env, code, valid, scope, growth => by
      cases code with
      | «let» d rest =>
        rw [checkAt] at valid
        split at valid
        · rename_i tail found
          exact BodyFrame.fill found (checkAt_sound rules separate same nodes next env tail valid scope growth)
        · cases valid
      | _ => simp [checkAt] at valid
  | .fillJoin again next, env, code, valid, scope, growth => by
      unfold checkAt at valid
      split at valid <;> try contradiction
      rename_i decl name ty discr reuse fresh
      split at valid <;> try contradiction
      rename_i suffix found
      simp only [Bool.and_eq_true] at valid
      exact scope.joinFill growth valid.1.1 (RouteWitness.joinFill?_sound found)
        (fun entered more => checkAt_sound rules separate same nodes again (decl :: env) _
          valid.1.2 entered more)
        (fun source more => checkAt_sound rules separate same nodes next env suffix valid.2 scope more)
  | .store next, env, code, valid, scope, growth => by
      rw [checkAt] at valid
      split at valid
      · rename_i rest after
        rw [Bool.and_eq_true] at valid
        exact BodyFrame.store valid.1 after
          (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
      · cases valid
  | .delete next, env, code, valid, scope, growth => by
      cases code with
      | del object rest =>
        rw [checkAt, Bool.and_eq_true] at valid
        exact BodyFrame.delete valid.1 (checkAt_sound rules separate same nodes next env rest valid.2 scope growth)
      | _ => simp [checkAt] at valid
  | .join body next, env, code, valid, scope, growth => by
      cases code with
      | jp decl rest =>
        simp only [checkAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at valid
        exact scope.join growth valid.1.1.2 (fun source more =>
          checkAt_sound rules separate same nodes body env decl.value valid.1.2 scope more)
          (fun context more => context.ordinary more
            (RouteWitness.check_sound_for same nodes next (decl :: env) rest valid.2))
      | _ => simp [checkAt] at valid
  | .branch body next, env, code, valid, scope, growth => by
      cases code with
      | jp decl rest =>
        simp only [checkAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at valid
        exact scope.join growth valid.1.1.2 (fun source more =>
          checkAt_sound rules separate same nodes body env decl.value valid.1.2 scope more)
          (fun context more =>
            checkAt_sound rules separate same nodes next (decl :: env) rest valid.2 context more)
      | _ => simp [checkAt] at valid
  termination_by structural witness => witness

/-- Selection of any arm dispatches to a checked body of that exact arm. -/
theorem armsAt_sound {ambient : JoinEnv}
    (rules : CallsIn bindings T frame fieldReads)
    (separate : BodyFrame.Separate profile)
    (same : primitives.withTable T =
      { original with call := (primitives.withTable T).call, applyClosure := primitives.applyClosure })
    (nodes : RouteWitness.Validates certified base module P callee tails drops (primitives.withTable T)) :
    ∀ witnesses env alts, armsAt bindings T profile base module P callee tails joins drops tags scalars
        closures excluded checked witnesses env alts = true →
      frame.Scope fieldReads (JoinEnv.ofList env) → JoinEnv.Extends ambient (JoinEnv.ofList env) →
      ∀ alt ∈ alts, frame.Runs fieldReads alt.getCode ambient
  | [], env, alts, valid, scope, growth => by
      cases alts with
      | nil => exact fun _ mem => nomatch mem
      | cons => cases valid
  | witness :: more, env, alts, valid, scope, growth => by
      cases alts with
      | nil => cases valid
      | cons first alts =>
        rw [armsAt, Bool.and_eq_true] at valid
        intro alt member
        rcases List.mem_cons.mp member with rfl | member
        · exact checkAt_sound rules separate same nodes witness env _ valid.1 scope growth
        · exact armsAt_sound rules separate same nodes more env alts valid.2 scope growth alt member
  termination_by structural witnesses => witnesses

end

/-- Every accepted body simulates the original impure code, under any
recursive call relation supplied by the counted module. -/
theorem check_sound {ambient : JoinEnv}
    (rules : Refines bindings T program runtime ids P primitives gives callee good definitions)
    (separate : BodyFrame.Separate profile)
    (same : primitives.withTable T =
      { original with call := (primitives.withTable T).call, applyClosure := primitives.applyClosure })
    (nodes : RouteWitness.Validates certified base module P callee tails drops (primitives.withTable T)) :
    ∀ witness code, check bindings T profile base module P callee tails joins drops tags scalars closures
        excluded checked witness code = true → frame.Runs fieldReads code ambient
  := fun witness code ok =>
    checkAt_sound (fun box valid rest => rules.step box valid rest) separate same nodes witness [] code ok
      BodyFrame.Scope.empty (JoinEnv.Extends.empty _)

/-- Selection of any arm dispatches to a checked body of that exact arm. -/
theorem checkArms_sound {ambient : JoinEnv}
    (rules : Refines bindings T program runtime ids P primitives gives callee good definitions)
    (separate : BodyFrame.Separate profile)
    (same : primitives.withTable T =
      { original with call := (primitives.withTable T).call, applyClosure := primitives.applyClosure })
    (nodes : RouteWitness.Validates certified base module P callee tails drops (primitives.withTable T)) :
    ∀ witnesses alts, checkArms bindings T profile base module P callee tails joins drops tags scalars
        closures excluded checked witnesses alts = true →
      ∀ alt ∈ alts, frame.Runs fieldReads alt.getCode ambient
  := fun witnesses alts ok =>
    armsAt_sound (fun box valid rest => rules.step box valid rest) separate same nodes witnesses [] alts ok
      BodyFrame.Scope.empty (JoinEnv.Extends.empty _)

end Witness

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
