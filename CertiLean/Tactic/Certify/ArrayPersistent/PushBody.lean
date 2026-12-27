/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Tactic.Certify.ArrayPersistent.PushCall

/-!
# Checking a copying push initializer

The checks are the standard body validator's object read, once read and erased external
call checks. This proof supplies the copying contract at the call site. In particular no
source step for an exclusive array is used to justify the copied result.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open Contract

/-- The external identifier emitted for the array push primitive. -/
def pushId := LP64ClightContext.sourceIdentifier "lean_array_push"

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {callee : GeneratedCallee program runtime}

/-- Static and once lookups without internal call targets. -/
abbrev Table (p : CheckedProgram) := BodyModule p fun _ => none

/-- A body with checked reads, persistent increments and one final copying push. -/
inductive Ready (callee : GeneratedCallee program runtime) (table : Table program) :
    Code .impure → Prop where
  | ground {d next} (ok :
          table.checkGroundReadAt callee.directContext callee.lowered.function d = true)
      (tail : Ready callee table next) : Ready callee table (.let d next)
  | once {d next i} (ok :
          table.checkOnceReadAt callee.directContext callee.lowered.function i d = true)
      (tail : Ready callee table next) : Ready callee table (.let d next)
  | inc {id n check next} (tail : Ready callee table next) :
      Ready callee table (.inc id n check true next)
  | push {d : LetDecl .impure} {args}
      (shape : d.value = .fap ``Array.push args)
      (ok : checkExternCall callee.toJoinedCallee [callee.declaration] d (.return d.fvarId)
        ``Array.push args pushId (ArrayCall.callee .push) "lean_array_push" [true, false, false]
        none = true) :
      Ready callee table (.let d (.return d.fvarId))

/-- Carry the input image through the reads and locals, then apply the copying
contract to the checked external call and return its result. -/
theorem Ready.located {table : Table program} {code : Code .impure}
    (ready : Ready callee table code)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (defined : functionAt program.input.definitions pushId = some (ArrayCall.callee .push))
    (includes : ContractLayer.IncludesOf [arrayPushCopyEntry] runtime ghost)
    {e : Entry} {a cap vs} {stored : Name → Option SourceValue} {value : Name → SourceValue}
    {reserved : Block → Prop} {rootMemory : Memory.State} {rootAllocation : BlockAllocation}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {result : ExecResult (CertiLean.Runtime.model (primitives stored a cap vs))}
    (placed : (StaticValues.mk table.statics value).PlacedAt callee.directContext program.input
      reserved rootAllocation rootMemory)
    (reads : ∀ e ∈ table.statics, e.1 ≠ ``Array.push ∧ stored e.1 = some (value e.1))
    (typed : ∀ entry ∈ table.cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled : ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident},
      (name, type, slot, cell) ∈ table.cells →
      ∀ {init : Clight.Ident} {initBlock : Block},
        (Global.ofProgram program.input).findSymbol init = some initBlock →
          RootFrame.OnceFilled (some ⟨reserved, rootMemory, callee.declaration.type⟩) program.input
            rootAllocation (value name) slot cell init)
    (cells : ∀ e ∈ table.cells, e.1 ≠ ``Array.push ∧ stored e.1 = some (value e.1))
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, callee.declaration.type⟩) none program runtime
      (primitives stored a cap vs) ids callee.directContext callee.lowered .stop .stop
      locals rootAllocation JoinEnv.empty result
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
        (ResultRelationAt (After e) program runtime (primitives stored a cap vs) ids
          ClightSemantics.Continuation.stop.callContinuation locals rootAllocation))
      code [] none [Before e a cap vs] := by
  induction ready with
  | inc _ ih => exact LocatedRecursiveWith.persistentInc_entryPremise (ih returns.increment_next)
  | ground ok _ ih =>
    obtain ⟨_, _, _, member, shape, object, other, required, mode, refMode, params, signature,
      resolution, notLocal⟩ := BodyModule.checkGroundReadAt_elim ok
    exact LocatedRecursiveWith.groundReadLetStep_entryPremise
      (frame := some ⟨reserved, rootMemory, callee.declaration.type⟩) (invariant := none)
      (nextInvariant := none) (statics := ⟨table.statics, value⟩)
      shape object other required mode refMode params signature resolution notLocal member placed
      (fun step => Step.reads step (reads _ member).1 (reads _ member).2)
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ execution relation tied =>
        Before.transport tied rfl (BlockAllocation.Extends.refl _) (fun _ _ _ => rfl)
          (localAgrees relation execution.destinationLookup execution.assignment))
      (ih returns.letDecl_next)
  | @once d next i ok _ ih =>
    obtain ⟨target, _, found, shape, type, other, required, mode, refMode, params,
      slot, cell, init, notLocal⟩ := BodyModule.checkOnceReadAt_elim ok
    have member : (target.name, d.type, target.slot, target.cell) ∈ table.cells := by
      rw [type]
      exact List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found)
    obtain ⟨_, sym⟩ := Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
      program.input.definitions _ target.initDefined
    exact LocatedRecursiveWith.onceReadLet_entryPremise (invariant := none)
      (premise := Before e a cap vs) (ids := target.ids) shape (typed _ member)
      (by rw [type]; exact target.surfaceEmission) target.slotLowering
      (by rw [type]; exact target.readName) other required mode refMode params
      target.onceResolution target.cellIdentifiers slot cell init notLocal namesNodup
      target.onceMember target.separated target.stateOffset (filled member sym)
      (fun step => Step.reads step (cells _ member).1 (cells _ member).2) trivial
      (fun _ _ _ _ _ relation ext frame tied => Before.preserve tied relation.runtime ext frame rfl)
      (fun _ _ _ _ _ outcome tied =>
        Before.transport tied rfl (BlockAllocation.Extends.refl _) (fun _ _ _ => rfl)
          (localAgrees outcome.finalRelation outcome.destinationLookup outcome.assignment))
      (ih returns.letDecl_next)
  | @push d args shape ok =>
    obtain ⟨call, named, symbol, notTail, outside, dropped, variables, type⟩ :=
      checkExternCall_sound shape (mem_of_functionAt defined) namesNodup rfl ok
    have ident : call.identifier = pushId := by
      have h := call.identifierResolution
      rw [symbol] at h
      exact (Option.some.inj h.symm)
    have fundef : call.fundef = ArrayCall.callee .push := by
      have h := functionAt_of_mem namesNodup call.member
      rw [ident, defined] at h
      exact Option.some.inj h.symm
    refine LocatedRecursiveWith.presentCallLetAt_of_lowering (invariant := none)
      (pre := Before e a cap vs) (post := After e)
      (fun _ _ _ _ _ relation _ _ ext _ frame tied =>
        Before.preserve tied relation.runtime ext frame rfl)
      (fun _ _ _ _ _ _ _ outcome _ _ tied =>
        After.transport tied rfl
          (localAgrees outcome.finalRelation outcome.destinationLookup outcome.assignment))
      call.toPresentLetTarget ?_ notTail
      (fun d member same => absurd same (outside d member))
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
      (fun destination _ _ _ emission _ lowering fresh =>
        call.callLowering destination emission lowering fresh)
      ?_ trivial ?_
    · intro values s t r _ h
      rw [named] at h outside
      erw [presentEntries_eq_presentBy, dropped, named, fundef]
      exact Step.call includes h.2 outside
    · intro values s t r step _
      rw [named] at step
      exact Step.result step type
    · refine LocatedRecursiveWith.returnLocal_at (fvarId := d.fvarId)
        ?_ returns.letDecl_next.returned
      intro allocation state memory freed rel free tied
      refine After.transport tied rfl fun b o lookup =>
        memory.freeList_agreesAt_of_blocks_ne ?_ free
      intro range member equal
      exact rel.avoidsReserved b (rel.heapAddressBelow lookup)
        (by rw [equal]; exact localBlock_of_mem_blocksOfLocals member)

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
