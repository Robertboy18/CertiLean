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

-- Successful decoding uniquely identifies the payload at either platform width.
example (read : Path → Decoder Nat) (p : Path) (v : View) (a : USize) :
    (usize read p).run v = some a ↔
      (read p).run v = some a.toNat ∧ USize.ofNat a.toNat = a := by
  rw [usize_run, convert_eq]

section
open Array.back._auto_1.certified

-- Even a table-enabled replay is proved at every relation of foreign answers.
example (gives : Source.Model.ForeignAnswers) :
    WarmTotal (cached_replay gives) cached_read (syntaxValue 512 []) Array.back._auto_1 :=
  total_warm gives

-- Construct a warm caller without assuming a successful C initializer.
example (gives : Source.Model.ForeignAnswers) : ∃ m, Warm (cached_replay gives) cached_read m :=
  Readback.inhabited (cached_readback gives)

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

section
-- A producer that has no supported startup replay still gives an exact load.
-- Its contents must be supplied separately, even for a one-field wrapper.
run_cmd do
  let c ← certifyCommand (← `(certilean Lean.instInhabitedConstantVal)) (some Once.maxDeclarations)
  unless c.totalScope?.any (·.output == .namedGlobal `Lean.instInhabitedConstantVal.default) do
    throwError "the slot's initialization obligation is missing"

open Lean.instInhabitedConstantVal.certified (total)
open Lean.instInhabitedConstantVal.certified renaming input → namedGetter
open CertiLean.EmitC.GroundLoad

example : Reads namedGetter "l_Lean_instInhabitedConstantVal_default"
    `Lean.instInhabitedConstantVal.default Lean.instInhabitedConstantVal.default
    (fun x : Inhabited Lean.ConstantVal => x.default) Lean.instInhabitedConstantVal := total

-- A caller may choose any initial contents. The proof of the returned
-- word needs neither a source decoder nor any runtime contract.
example (m : Memory.State) (w : Value)
    (h : Stored namedGetter
      (EmitC.LP64ClightContext.sourceIdentifier "l_Lean_instInhabitedConstantVal_default") m w)
    (rt : Concrete.Runtime.Interface) :
    TotalCorrect (clightMemorySystem namedGetter.program rt namedGetter.function)
      ((CertiLean.EmitC.GroundLoad.inputs namedGetter rt m).atCalls fun _ _ h => h)
      (exactWord.outputs namedGetter.program rt) (fun _ => w) := by
  obtain ⟨_, read⟩ := total.2.2.2
  exact (read m w h rt).1

end

section
-- A direct assignment can point to an object which itself holds a scalar array.
run_cmd do
  let c ← certifyCommand (← `(certilean ByteArray.instInhabitedIterator)) (some Once.maxDeclarations)
  unless c.total? == some (``ByteArray.instInhabitedIterator ++ `certified.total) &&
      c.totalScope?.any (·.output == .assignedData) do
    throwError "the checked assignment was replaced by a caller obligation"

open ByteArray.instInhabitedIterator.certified renaming input → getterInput
open ByteArray.instInhabitedIterator.certified (total cached_replay)

example (gives : Source.Model.ForeignAnswers) (rt : Concrete.Runtime.Interface)
    (placed : ∃ m, Assigned.Warm getterInput `ByteArray.instInhabitedIterator.default
      "l_ByteArray_instInhabitedIterator_default" (cached_replay gives) m) :
    TotalCorrect (clightMemorySystem getterInput.program rt getterInput.function)
      (Assigned.inputs getterInput rt `ByteArray.instInhabitedIterator.default
        "l_ByteArray_instInhabitedIterator_default" (cached_replay gives) placed)
      (((wrap Inhabited.mk (onTag 0 false
        (withField (withField (build ByteArray.Iterator.mk) 0 byteArray) 1 nat)
        (noTag ByteArray.Iterator)) []).result dispatcherIds).outputs getterInput.program rt)
      (fun _ => ByteArray.instInhabitedIterator) := total gives rt

-- The same bytes have distinct readings at the two element widths. A width
-- mismatch fails even when the length is a multiple of both widths.
private def scalars (h : CertiLean.Runtime.Header) (width : Nat) (bs : List UInt8) : View :=
  arrayView { CertiLean.Runtime.State.empty with
    heap := fun _ => some ⟨h, .scalarArray width (bs.length / width) (bs.length / width) bs⟩
    next := 1 } (.heap 0)

example (h : CertiLean.Runtime.Header) (bs : List UInt8) :
    (byteArray []).run (scalars h 1 bs) = some ⟨bs.toArray⟩ := rfl

example (h : CertiLean.Runtime.Header) :
    (floatArray []).run (scalars h 8 [66, 0, 0, 0, 0, 0, 248, 127]) =
      some ⟨#[Float.ofBits 0x7ff8000000000042]⟩ := rfl

example (h : CertiLean.Runtime.Header) (bs : List UInt8) :
    (byteArray []).run (scalars h 8 bs) = none ∧
    (floatArray []).run (scalars h 1 bs) = none := ⟨rfl, rfl⟩

open CertiLean.Source.Model in
example (v : View) (p : Path) (i : Int) (small : IntSmall i) :
    (immediate intOfPayload intPayload p).run v = some i ↔
      (nat p).run v = some (intPayload i) := by
  rw [immediate, convert_eq, and_iff_left (intOfPayload_intPayload small)]

-- A packed field may straddle word boundaries. Truncation must not
-- supply zeroes for missing bytes.
example : (packed 0 7 2 []).run (groundView (.constructor 0 [] [2 ^ 56, 3])) =
    some 769 := rfl
example : (packed 0 7 2 []).run (groundView (.constructor 0 [] [2 ^ 56])) = none := rfl

-- A temporary can be freed before publication. A live root can have
-- spare capacity. Neither the gap nor an undersized buffer can be read.
private def sparseText (cap : Nat) : CertiLean.Runtime.State :=
  { CertiLean.Runtime.State.empty with
    heap := fun i => if i = 1 then
        some ((Source.Model.stringObject "x" cap).withReferences .uncounted)
      else none
    next := 2 }

example : Graph.rooted true (sparseText 8) 1 = true ∧
    Graph.rooted true (sparseText 8) 0 = false ∧
    Graph.rooted true (sparseText 1) 1 = false ∧
    Graph.check (sparseText 8) = false := by decide

#assert_axioms total
end

#assert_axioms prefix CertiLean.EndToEnd.Cached

end CertiLeanTest.Cached
