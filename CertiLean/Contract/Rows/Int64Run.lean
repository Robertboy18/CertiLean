/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ActiveLocals
public import CertiLean.Contract.Rows.Int.ArithBig
public import CertiLean.Contract.Rows.Int64Sint

/-!
# Signed 64-bit conversion on every machine word

The outer cast and assignment preserve the bit pattern, and so does the cast of the argument in
`lean_isize_to_int`. Large results use the
existing contract of `lean_big_int64_to_int`. The fresh result survives the
return from both Clight frames.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers clight1Int64ToIntFunction
  clight1LongToIntFunction)
open CertiLean.Source.Model (IntSmall)

local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {ghost : MpzGhost} {ids : Identifiers}
  {headerIds : InlineHeaderClight.Identifiers} {arg : Clight.Ident}

/-- The LP64 wrapper, `lean_int64_to_int_sint` or `lean_isize_to_int` (`widen`), passes the
original word to `lean_int64_to_int` and preserves a fresh MPZ result across reclamation of its own
locals. -/
theorem longToInt_callReturn {widen : Bool}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : ids.argument ≠ arg)
    (target : CallTarget program
      (clight1LongToIntFunction widen (objectPointer headerIds) ids arg) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program
      (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (big : ExternalTarget program
      (clight1Int64ToIntFunction (objectPointer headerIds) ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      (objectPointer headerIds) Clight.defaultCallingConvention)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed) (x : Int64) (initial : Memory.State)
    (admitted : ∀ m, initial.PreservesExistingBlocks m → Contract.IntArith.family.Admits ghost m) :
    CallReturnsInt program runtime ghost
      (clight1LongToIntFunction widen (objectPointer headerIds) ids arg) [.long x.toUInt64]
      initial x.toInt := by
  by_cases small : IntSmall x.toInt
  · obtain ⟨final, kept, run⟩ :=
      (IntArith.computes_longToInt_small boxIds distinct target boxTarget boxPointer
        small).callReturn initial
    exact ⟨_, final, kept, Contract.IntArith.intOf_tagged ghost final small,
      fun large => absurd small large, run⟩
  let fn := clight1LongToIntFunction widen (objectPointer headerIds) ids arg
  have parameters : fn.parameters = [(ids.argument, ScalarClight.uint64Type)] := rfl
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty program runtime fn
    [.long x.toUInt64] initial (by simpa [fn, clight1LongToIntFunction] using distinct)
    (by simp only [parameters, List.mem_singleton]; rintro _ rfl; exact .long _ _) rfl
  let read := Laws.byValueAssignment program runtime
  obtain ⟨_, paramLookup, paramRead⟩ := entry.singletonParameterDereference parameters rfl
    (read.byValueReadback (.long _ _) (fun _ => rfl))
  obtain ⟨argBlock, argLookup⟩ := entry.localLookup
    (show (arg, ScalarClight.signedLongType) ∈ fn.parameters ++ fn.variables by
      simp [fn, clight1LongToIntFunction])
  obtain ⟨stored, assign, frame⟩ := (Memory.ActiveLocals.ofEntry entry).store entry argLookup
    (.long _ _) (.long x.toUInt64)
  have argRead := read.byValueReadback (type := ScalarClight.signedLongType) (.long _ _)
    (fun _ => rfl) assign
  have range : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 :=
    ⟨Int64.le_toInt x, Int64.toInt_lt x⟩
  obtain ⟨rv, after, preserved, reading, fresh, run⟩ :=
    int64ToInt_big_callReturn big contracts framed range small stored
      fun m keep => admitted m (frame.preserved.trans keep)
  obtain ⟨block, rfl, above, below, count, writable⟩ := fresh small
  obtain ⟨final, free, kept⟩ := (frame.afterCall preserved).free entry
  have agree : after.AgreesAt final block := by
    apply after.freeList_agreesAt_of_blocks_ne _ free
    intro range member eq
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact (Nat.not_lt_of_ge above) (eq.symm ▸ frame.allocated.blockValid lookup)
  have back : ghost.intOf final (.pointer block Offset.zero) = some x.toInt := by
    simp only [MpzGhost.intOf, ite_true] at reading ⊢
    rw [framed.agrees agree]
    exact reading
  refine ⟨_, final, kept, back, fun _ =>
    ⟨block, rfl, Nat.le_trans frame.preserved.frontierMonotone above, ?_, ?_, ?_⟩, ?_⟩
  · rwa [Memory.State.nextBlock_freeList free]
  · unfold DecRef.CountAt at count ⊢
    rwa [← agree.load]
  · rwa [← agree.validAccess .int32 0 .writable]
  have word : Contract.IntArith.int64Word x.toInt = x.toUInt64 := IntArith.ofNat_toInt_emod x
  rw [word] at run
  intro caller dest callerLocals callerTemps continuation
  let ret := Clight.Statement.return
    (some (.tempVariable ids.resultTemporary (objectPointer headerIds)))
  obtain ⟨_, called⟩ := run fn ids.resultTemporary locals temps
    (.sequence ret (.call (some dest) caller callerLocals callerTemps continuation))
  exact ⟨_, .cons (.internalFunction entry) <| .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <| .cons (.assign (.local argLookup)
      (.cast (.lvalue (.local paramLookup) paramRead) rfl) rfl assign) <|
    .cons .skipSequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (target.callStep (entry.localAbsent target.absent)
      (by
        cases widen
        · exact .cons (.lvalue (.local argLookup) argRead) rfl .nil
        · exact .cons (.cast (.lvalue (.local argLookup) argRead) rfl) rfl .nil)) <|
    called.trans <|
    .cons .skipSequence <| .cons (.returnSome
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self rfl free) <| .single .returnState⟩

end CertiLean.Tactic.Header.IntArithBig
