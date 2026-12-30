/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.Literal
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Contract.BuildText
public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Simulation.Concrete.Body.Ground

meta import CertiLean.Contract.Rows.Inline.NewObjects
meta import CertiLean.Contract.Rows.Inline.Literal
meta import CertiLean.Source.Claim.FreshCall
import all Lean.DocString.Links

/-!
# Runtime functions that copy a build string

The functions `lean_system_platform_target`, `lean_version_get_special_desc`,
`lean_manual_get_root` and `lean_get_githash` return
`lean_mk_string` of a literal. The call reads the literal from the program's global
memory. Only copying the UTF-8 buffer into a Lean string is a runtime contract.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.BuildString

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline CertiLean.EmitC
open CertiLean.Source.Model (BuildText FreshCall)
open Literal
open ObjectBody (straight object t1)

local notation "cName" => LP64ClightContext.sourceIdentifier
local notation "ctx" => LP64ClightContext.context

open CertiLean.Source.Claim (stringAllocationMemory_fresh stringRep stringRep_iff stringRepAt_transfer)
open CertiLean.CompCert.V318.Concrete.Laws

/-- The part of `lean_mk_string` used by a call on a given NUL-terminated
UTF-8 literal. Its argument must point to the literal in the input memory. -/
def copy (text : String) : Contract.Entry where
  spec := ⟨"lean_mk_string", [RuntimeHeaderClight.charPointerType ctx], object⟩
  rule _ args m v out := ∃ b, args = [.pointer b Offset.zero] ∧
    '\x00' ∉ text.toList ∧ m.validBlock b ∧ Global.GeneratedStringReadback m b text ∧
    v = .pointer m.nextBlock Offset.zero ∧
    stringAllocationMemory m b 0 text.utf8ByteSize text.length = some out

/-- The functions in `lean.h`, lines 3780–3786 and 3796–3798, and `runtime/platform.cpp`,
line 52, ignore the unit argument. -/
def code (symbol text : String) : Code where
  symbol := symbol
  function :=
    { returnType := object
      callingConvention := Clight.defaultCallingConvention
      parameters := [(cName "_unit", object)]
      variables := []
      temporaries := [(t1, object)]
      body := .sequence
        (.call (some t1) (.variable (cName "lean_mk_string")
          (.function [RuntimeHeaderClight.charPointerType ctx] object Clight.defaultCallingConvention))
          [LiteralStringLowering.clightExpr ctx text (literalId text)])
        (.return (some (.tempVariable t1 object))) }
  callees := [coldFunction (copy text), ToClight.stringGlobal ctx (literalId text) text]
  contracts := [copy text]
  dropped := [false]

variable {p : CheckedProgram} {symbol text : String} {m : Memory.State}

/-- Initialization of any program containing the code installs the literal. -/
theorem installed (within : (code symbol text).In p)
    (init : Global.initialMemory p.input = some m) : Ready p text m :=
  Global.initialMemory_generatedStringReadback p.input ctx m (literalId text) text
    within.nodup (within.callee (.tail _ (.head _))) init

/-- A literal identifier cannot be the wrapper's unit parameter. -/
theorem outside (text : String) : literalId text ≠ cName "_unit" := by
  intro same
  have eq := congrArg _root_.String.length (LP64ClightContext.sourceIdentifier_injective same)
  simp [ToClight.stringSymbol, _root_.String.length_append] at eq
  change 12 + text.length = 5 at eq
  omega

/-- The wrapper reads the literal, calls the allocator once, and returns a
fresh string with those bytes to any caller. Freeing the unit parameter
retains the new block and every block present on entry. -/
theorem returns {runtime : Interface} {ghost : MpzGhost}
    (within : (code symbol text).In p)
    (contract : ContractLayer.IncludesOf (code symbol text).contracts runtime ghost)
    (ok : '\x00' ∉ text.toList) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    (ready : Ready p text m) :
    Returned p runtime (code symbol text).function [.long (taggedWord 0)] m
      (fun out v => stringRep.Fresh m out text v) := by
  let f := (code symbol text).function
  have byVal : ∀ param ∈ f.parameters, ByValueType param.2 := byValue_parameters rfl
  obtain ⟨locals, temps, body, entry⟩ :=
    functionEntry_nonempty p runtime f [.long (taggedWord 0)] m
      (by change [cName "_unit"].Nodup; decide +kernel) byVal rfl
  have entered := Memory.functionEntry_preservesExistingBlocks p runtime entry
  obtain ⟨b, found, valid, read⟩ := ready.keep entered
  have lit : LiteralStringArgumentMemory body (.pointer b Offset.zero) text :=
    ⟨b, rfl, valid, read⟩
  obtain ⟨_, exit, eq, made, fresh⟩ := stringAllocationMemory_fresh lit fits
  cases eq
  obtain ⟨_, _, ⟨_, arg, _, _, _, rfl, alloc⟩, called⟩ :=
    contract.outcome (entry := copy text) (.head _)
      (arguments := [.pointer b Offset.zero]) (memory := body)
      (result := .pointer body.nextBlock Offset.zero) (finalMemory := exit)
      ⟨b, rfl, ok, valid, read, rfl, made⟩
  cases arg
  cases Option.some.inj (alloc.symm.trans made)
  have kept := (stringAllocationMemory_objectAllocationMemory made).preservesExistingBlocks
  have frame := FrameMemory.ofFunctionEntry entry byVal ⟨fun _ => rfl, trivial⟩
    (var := declaredParameterValue? f.parameters [.long (taggedWord 0)])
    member_of_declaredParameterValue?
  obtain ⟨final, free⟩ :=
    (frame.preserved kept).allocated.freeLocalsExists
      ((functionEntryLocalBlocksInjective p runtime) entry)
  refine ⟨.pointer body.nextBlock Offset.zero, final, (entered.trans kept).freeList
    (Memory.functionEntry_blocksOfLocalsFresh p runtime entry) free, ?_, CallReturns.back ?_⟩
  · obtain ⟨held, _, eq, new, live, count, pos, word⟩ := fresh
    cases eq
    have agree : exit.AgreesAt final body.nextBlock := by
      refine exit.freeList_agreesAt_of_blocks_ne (fun range member same => ?_) free
      obtain ⟨_, _, lookup⟩ := Concrete.Runtime.localBlock_of_mem_blocksOfLocals member
      exact new (same ▸ frame.allocated.blockValid lookup)
    refine ⟨stringRep_iff.mpr (stringRepAt_transfer (fun _ _ _ => (agree.load _ _).symm)
        (agree.loadBytes _ _).symm (stringRep_iff.mp held)), _, rfl,
      fun h => new (entered.validBlock h), ?_, count, pos, (agree.load _ _).symm.trans word⟩
    unfold Memory.State.validBlock
    rw [exit.nextBlock_freeList free]
    exact live
  · have target : ExternalTarget p f (cName "lean_mk_string") (copy text).external
        [RuntimeHeaderClight.charPointerType ctx] object Clight.defaultCallingConvention :=
      ⟨within.nodup, within.callee (.head _), by
        change cName "lean_mk_string" ∉ [cName "_unit"]
        decide +kernel⟩
    have passed : EvalExprList (clightModel p runtime) locals temps body
        [LiteralStringLowering.clightExpr ctx text (literalId text)]
        [RuntimeHeaderClight.charPointerType ctx] [.pointer b Offset.zero] :=
      .cons (.addressOf (.global (entry.localAbsent (by
        change literalId text ∉ [cName "_unit"]
        exact fun h => outside text (List.mem_singleton.mp h))) found)) rfl .nil
    intro caller result callerLocals callerTemps k
    exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry <|
      .cons .sequence <| (target.callSteps
        (entry.localAbsent target.absent) passed called).trans <| .cons .skipSequence <|
          .cons (.returnSome (.temp rfl) rfl free) (.single .returnState)⟩
/-- Test that a C unit with just the wrapper and its dependencies initializes. -/
def initializes (c : Code) : Bool :=
  (Global.initialMemory (c.unit [] _ rfl).input).isSome

/-- Any of these build queries whose header returns the build literal.
The used literals are taken from the very Lean build being checked. -/
theorem refines (q : BuildText)
    (foreign : "lean_mk_string" ≠ q.symbol)
    (distinct : ((code q.symbol q.literal).definitions.map Prod.fst).Nodup)
    (init : initializes (code q.symbol q.literal) = true) :
    RefinesLiteral (FreshCall.table.Step (.build q)) q.literal (code q.symbol q.literal) := by
  constructor
  · exact fun ⦃_ _⦄ within init => installed within init
  · intro p within ids runtime ghost contract vs s t r step
    obtain ⟨c, small, rfl, rfl, rfl⟩ := step
    have zero : c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    subst c
    intro reserved w m args caller locals temps k temp rel ready valid related _
    change w.ArgumentsRelation [.tagged 0] args at related
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := head.bound_of_tagged
      obtain ⟨_, out, kept, ⟨_, block, rfl, fresh, live, _⟩, run⟩ :=
        returns within contract q.wellFormed.1 q.wellFormed.2 ready
      obtain ⟨later, ext, _, _, state, value⟩ :=
        rel.allocateFresh kept (Nat.le_of_not_lt fresh) live (fun h => fresh (valid _ h))
          (.initialString q.literal) (CertiLean.Runtime.HeapObject.initialString_valid _)
          (fun _ _ _ eq => by cases eq)
      obtain ⟨traces, steps⟩ := run caller temp locals temps k
      exact ⟨_, out, later, traces, steps, ext, kept.preservesReservedBlocks valid, state,
        Ready.keep ready kept, value, trivial⟩
  · intro c member
    obtain rfl := List.mem_singleton.mp member
    exact foreign
  · let p := (code q.symbol q.literal).unit [] _ rfl
    obtain ⟨m, run⟩ := Option.isSome_iff_exists.mp init
    let w := BlockAllocation.ofBlocks m [] (by simp) .nil
    have rel : AllocationStateRelation EndToEnd.dispatcherIds (fun _ => False) w
        (GroundStatics.initialSource w.sourceNext (fun _ => "")) m :=
      .ofInitialSource (fun _ _ h => h.elim) rfl _
    have within : (code q.symbol q.literal).In p :=
      ⟨distinct, List.Subset.refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    refine ⟨p, _, w, m, [.tagged 0], _, _, _, [.long (taggedWord 0)], within, run,
      ⟨0, Nat.zero_lt_one, rfl, rfl, rfl⟩, rel, ?_, fun _ => .cons rfl .nil⟩
    exact .cons ⟨.tagged 0 (by decide), trivial⟩ .nil

/-- The target triple in this Lean build. -/
theorem target : RefinesLiteral (FreshCall.table.Step (.build .target)) BuildText.target.literal
    (code BuildText.target.symbol BuildText.target.literal) :=
  refines _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The suffix used in this Lean build's version string. -/
theorem specialDesc :
    RefinesLiteral (FreshCall.table.Step (.build .specialDesc)) BuildText.specialDesc.literal
      (code BuildText.specialDesc.symbol BuildText.specialDesc.literal) :=
  refines _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Resolve all the string queries through one rule. The manual root is the
header literal, before the caller consults the environment. -/
@[inline_family BuildText.all BuildText.name]
theorem queries (q : BuildText) :
    RefinesLiteral (FreshCall.table.Step (.build q)) q.literal (code q.symbol q.literal) := by
  cases q with
  | target => exact target
  | specialDesc => exact specialDesc
  | githash | manualRoot =>
    exact refines _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertiLean.Tactic.Header.Inline.BuildString
