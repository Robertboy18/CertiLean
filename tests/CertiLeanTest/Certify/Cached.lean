/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Run
import CertiLean.Tactic.Certify.Report.Claim.Roles
import Init.CbvSimproc
import Init.Data.Array.Basic
import Init.System.Uri

/-! # Warm and constructed entry claims of object getters -/

namespace CertiLeanTest.Cached

open Lean Elab CertiLean CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EndToEnd CertiLean.EndToEnd.Cached CertiLean.Source.Claim

/-- Require the checked linked replay, the exact representation and both claims. -/
private def check (stx : Syntax) (f : Name) (rep : TotalRepresentation) :
    Command.CommandElabM Unit := do
  let c ← certifyCommand stx (some Once.maxDeclarations)
  unless c.total? == some (f ++ `certified.total) do throwError "missing constructed claim"
  let some scope := c.totalScope? | throwError "missing scope"
  unless scope.runtime matches .every do throwError "unexpected runtime"
  unless scope.inputs.isEmpty && scope.output == rep do throwError "unexpected representation"
  let env ← getEnv
  let warm := f ++ `certified.total_warm
  for suffix in [`cached_read, `cached_replay, `cached_readback, `total_warm, `total, `total_after_cells,
      `stored.cached_ready] do
    unless certificateOwner? (f ++ `certified ++ suffix) == some f do
      throwError "unchecked certificate suffix {suffix}"
  unless CertiLeanCertify.claimWarmTotal? env f #[warm] == some warm &&
      CertiLeanCertify.claimWarmTotal? env f #[] == none do throwError "wrong warm reporting"
  let ready := f ++ `certified.stored.cached_ready
  let claim := f ++ `certified.total_after_cells
  let proved := #[claim, warm, ready]
  unless CertiLeanCertify.claimTotalAfterCells? env f proved == some claim &&
      (CertiLeanCertify.claimTotalAfterCells? env f #[claim, warm]).isNone do
    throwError "wrong initialized claim"
  let type := (← getConstInfo claim).type
  let some form := CertiLeanCertify.claimForm? env type | throwError "missing initialization scope"
  unless form.memories == .start && form.premises.isEmpty &&
      (CertiLeanCertify.unlistedBinders env claim type).isEmpty do
    throwError "unexpected startup premises"
  -- The file, replay, runtime, checked order and response relation must all agree.
  let accepts := fun t => (CertiLeanCertify.cachedInitialization? env t).isSome
  let swap (x y : Name) := type.replace fun e => if e.isConstOf x then some (mkConst y) else none
  let wrongOrder := type.replace fun e =>
    if e.isAppOfArity ``Initialized 9 then
      some (mkAppN e.getAppFn (e.getAppArgs.set! 4 (mkConst ``Runtime.InitializerOrder.done)))
    else none
  let wrongRuntime := type.replace fun e =>
    if e.isAppOfArity ``RouteRuntime 4 then
      some (mkAppN e.getAppFn (e.getAppArgs.set! 1 (mkBVar 1)))
    else none
  if accepts wrongOrder || accepts wrongRuntime ||
      accepts (swap (f ++ `certified.stored.input) (f ++ `certified.input)) ||
      accepts (swap (f ++ `certified.cached_replay) (f ++ `certified.record)) ||
      (Answers.quantified type && accepts (type.bindingBody!.instantiate1 Answers.emptyE)) then
    throwError "a mismatched startup was accepted"
  unless env.contains (f ++ `certified.refines_initial_cells) do throwError "missing initializers"

run_cmd do
  check (← `(certilean Lean.Parser.Attr.cbvSimprocAttr)) ``Lean.Parser.Attr.cbvSimprocAttr .cachedParser

run_cmd do
  check (← `(certilean Array.back._auto_1)) ``Array.back._auto_1 .cachedSyntax

section
open Lean.Parser.Attr.cbvSimprocAttr.certified

-- Each program entry uses a genuine graph placement and publication.
example (rt : Concrete.Runtime.Interface) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (inputs cached_replay cached_read rt cached_readback.caller)
      (((parser 512 []).result dispatcherIds).outputs input.program rt)
      (fun _ => Lean.Parser.Attr.cbvSimprocAttr) := total rt

/-- Some non-structural fields from a nested parser node. -/
private def parts : ParserDescr → Option (Nat × String × Bool)
  | .node _ n (.binary _ (.nonReservedSymbol s b) _) => some (n, s, b)
  | _ => none

-- Changing the precedence, UTF-8 spelling or Boolean byte changes the result.
example {value final} (ran : cached_replay.run = some (value, final))
    (wrong : Nat × String × Bool) (diff : wrong ≠ (1022, "cbv_simproc", false)) :
    ((parser 512 []).run (source final.view (value cached_read.name))).bind parts ≠ some wrong := by
  rw [cached_readback.value ran]
  exact fun eq => diff (Option.some.inj eq.symm)

-- A theorem for a different root cannot supply this report.
run_cmd do
  let info ← getConstInfo ``Lean.Parser.Attr.cbvSimprocAttr.certified.total_warm
  if CertiLeanCertify.cachedWarm ``Array.back._auto_1 info.type then throwError "wrong getter accepted"

-- Instantiate the initializer runtime at its least implementation. The
-- warm caller and the subsequent total proof share the last C memory.
example (digits : Runtime.DigitTable) (rt : Concrete.Runtime.Interface) :
    ∃ initial last, Global.initialMemory stored.program.input = some initial ∧
      Warm cached_replay stored.cached_read last ∧
      TotalCorrect (clightMemorySystem stored.program rt stored.function)
        (callsFrom stored.program rt last)
        (((parser 512 []).result dispatcherIds).outputs stored.program rt)
        (fun _ => Lean.Parser.Attr.cbvSimprocAttr) := by
  obtain ⟨_, _, _, initial, last, _, _, _, _, start, _, warm, total⟩ :=
    (total_after_cells _ (RouteRuntime.least [] .none stored.program)).calls digits
  exact ⟨initial, last, start, warm, total rt⟩

#assert_axioms total total_warm cached_readback total_after_cells stored.cached_ready
end

section
open Array.back._auto_1.certified

-- Even a table-enabled replay is proved at every relation of foreign answers.
example (gives : Source.Model.ForeignAnswers) :
    WarmTotal (cached_replay gives) cached_read (syntaxValue 512 []) Array.back._auto_1 :=
  total_warm gives

-- Construct a warm caller without assuming a successful C initializer.
example (gives : Source.Model.ForeignAnswers) : ∃ m, Warm (cached_replay gives) cached_read m :=
  (cached_readback gives).inhabited

#assert_axioms total total_warm cached_readback total_after_cells stored.cached_ready
end

variable {input : Closing.Input} {r : input.ObjectColdRead} {p : Replay} {m : Memory.State}

-- A cold flag cannot be presented as the warm caller premise.
example {cell : Block} (symbol : (Global.ofProgram input.program.input).findSymbol r.cell = some cell)
    (cold : m.load .int32 cell 0 = some (.int 0)) : ¬Warm p r m := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, found, _, _, ready, _⟩
  obtain rfl := Option.some.inj (symbol.symm.trans found)
  rw [cold] at ready
  contradiction

-- A tagged word in the slot cannot replace the pointer to the replayed root.
example {slot : Block} {n : UInt64}
    (symbol : (Global.ofProgram input.program.input).findSymbol r.slot = some slot)
    (immediate : m.load .int64 slot 0 = some (.long n)) : ¬Warm p r m := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, found, _, _, _, _, cached⟩
  obtain rfl := Option.some.inj (symbol.symm.trans found)
  rw [immediate] at cached
  cases Option.some.inj cached

open CertiLean.EmitC.ToClight

/-- The code point must represent the character exactly. -/
example (v : View) (p : Path) (c : Char) :
    (immediate Char.ofNat Char.toNat p).run v = some c ↔ (nat p).run v = some c.toNat :=
  immediate_iff Char.ofNat_toNat v p c

-- No loss of the most significant bit in a tagged byte.
example : (immediate UInt8.ofNat UInt8.toNat []).run (groundView (.boxed 256)) = none := by
  decide +kernel

-- An empty collection requires no element reader. Reading any element with
-- the same rejecting reader must still fail.
example {A : Type} :
    (readArray (noTag A) []).run (groundView (.array [])) = some #[] := rfl

example {A : Type} (x : GroundValue) :
    (readArray (noTag A) []).run (groundView (.array [x])) = none := rfl

-- A list of characters initialized without ground pointers, using both
-- direct assignments and once cells. Its proof quantifies over every runtime.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean System.Uri.UriEscape.rfc3986ReservedChars

example (rt : Runtime.Interface) : TotalCorrect
    (clightMemorySystem System.Uri.UriEscape.rfc3986ReservedChars.certified.input.program rt
      System.Uri.UriEscape.rfc3986ReservedChars.certified.input.function)
    (inputs System.Uri.UriEscape.rfc3986ReservedChars.certified.cached_replay
      System.Uri.UriEscape.rfc3986ReservedChars.certified.cached_read rt
      System.Uri.UriEscape.rfc3986ReservedChars.certified.total_warm.readback.caller)
    (((list (immediate Char.ofNat Char.toNat) 512 []).result dispatcherIds).outputs
      System.Uri.UriEscape.rfc3986ReservedChars.certified.input.program rt)
    (fun _ => System.Uri.UriEscape.rfc3986ReservedChars) :=
  System.Uri.UriEscape.rfc3986ReservedChars.certified.total rt

#assert_axioms prefix CertiLean.EndToEnd.Cached

end CertiLeanTest.Cached
