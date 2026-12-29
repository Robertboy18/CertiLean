/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.WarmBinary.Execute
public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.EndToEnd.Contract.TablesCellInitial

/-!
# A binary call with an initialized operand

The second argument is read by the emitted once call. The memory witnessing
initialization is chosen before the first argument is represented. Extending
that memory admits heap numbers of any size.
-/

@[expose] public section

namespace CertiLean.EmitC.StoredCall
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics Concrete.Laws
open CertiLean.Runtime.Header.Inline (FrameMemory declaredParameterValue? declaredParameterValue?_cons_self pendingContinuation)
open CertiLean.EmitC.Simulation
open Tactic.Header Tactic.Header.WarmBinary Tactic.Header.Inline Tactic.Header.Inline.Numbers
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement
open Source.Model

variable {p : CheckedProgram} {s : Site} {payload : Nat} {m : Memory.State}

/-- The tagged operand is installed at the actual addresses read by the code.
Other live blocks, including heap arguments, may have been added since then. -/
def Installed (p : CheckedProgram) (s : Site) (payload : Nat) (m : Memory.State) : Prop :=
  ∃ (statics : OnceStatics) (reserved : Block → Prop) (allocation : BlockAllocation)
      (name : Lean.Name) (initial memory : Memory.State),
    statics.Warm p.input reserved allocation memory ∧
    (name, s.slot, s.cell) ∈ statics.cells ∧ statics.value name = .tagged payload ∧
    Global.initialMemory p.input = some initial ∧ memory.nextBlock = initial.nextBlock ∧
    memory.PreservesExistingBlocks m

/-- A discharged initializer claim supplies a common starting memory. -/
theorem installed {base ds cells inits values P fn d k}
    (closed : ContractOnceClosedCellRuns base p ds cells inits values P fn d k)
    (name : Lean.Name) (member : (name, s.slot, s.cell) ∈ cells.map fun e => (e.1, e.2.2))
    (stored : values name = .tagged payload) :
    ∃ m, Installed p s payload m := by
  obtain ⟨⟨initial, start, addr, a, objects, world, memory, frontier, agree, warm, _⟩, _⟩ := closed
  exact ⟨memory, _, _, a, name, initial, memory, warm, member, stored, start, frontier, .refl _⟩

/-- Enter the wrapper, save the value of the once read, execute the callee
and read back its result after releasing the frame. The callee may allocate
a new result or return a reference to one of its arguments. -/
theorem execute {fn callee : Clight.Function} {ids : OnceHeaderClight.Identifiers}
    {B : Type} {out : MemRep B} {result : B} {a : Value}
    (ready : Ready p fn callee s ids)
    (abi : functionType callee = .function [ptr, ptr] ptr Clight.defaultCallingConvention)
    (init : Installed p s payload m)
    (cast : CastedValue (clightModel p (chosenBase p MpzGhost.ofExtent)) ptr a)
    (run : ∀ body, m.PreservesExistingBlocks body →
      DirectCall.Outcome p (.internal callee) [a, .long (taggedWord payload)] m body out result) :
    Numbers.Returns p (chosenBase p MpzGhost.ofExtent) fn [a] m out result := by
  let rt := chosenBase p MpzGhost.ofExtent
  obtain ⟨_, _, _, _, _, _, warm, member, stored, initialized, frontier, loaded⟩ := init
  obtain ⟨locals, temps, entered, after, entry, frame, read⟩ := ready.enter (r := rt) warm
    member stored ready.target.namesNodup initialized frontier loaded cast
  let w := Value.long (taggedWord payload)
  obtain ⟨b, found⟩ := entry.localLookup
    (show (s.saved, ptr) ∈ fn.parameters ++ fn.variables by simp [ready.vars])
  obtain ⟨assigned, set⟩ := (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := rt)
    frame.allocated).scalar (value := w) (.pointer _ _) found
  have saved := frame.assignBy Program.eq_of_declarationTypeBEq entry found
    (.pointer _ _) (v := w) (fun _ => rfl) set
  have sep : s.arg ≠ s.saved := by
    have h := ready.unique
    simp [ready.params, ready.vars] at h
    exact h.1.1
  have eval : EvalExprList (clightModel p rt) locals (temps.set s.first w) assigned
      [.variable s.arg ptr, .variable s.saved ptr] [ptr, ptr] [a, w] := by
    refine .cons (saved.evalVar _ _ _ a ?_) (cast _) (.cons (saved.evalVar _ _ _ w ?_) rfl .nil)
    · simp only [ite_eq_right sep, ready.params]
      exact declaredParameterValue?_cons_self _ _ ptr_eq
    · simp only [ite_true, ptr_eq]
  let l : DirectCall.Layout := ⟨fn.parameters, [s.arg, s.saved], s.callee, s.label, s.result, s.second⟩
  obtain ⟨final, v, _, holds, _, steps⟩ :=
    DirectCall.finish (ty := ptr) (l := l) (owned := m.validBlock) (out := fun t v => out.holds t result v)
      entry (.pointer _ _) ready.ret.symm ready.target.namesNodup ready.target.member
      ready.target.absent abi (by simp [l, ready.vars]) eval (fun _ h => h)
      saved.allocated (saved.preserves.outside _) (run _ saved.preserves)
  obtain ⟨_, first⟩ := read (pendingContinuation [save s.saved s.first, suffix s.toLayout callee] .stop)
  have bodyRun : ∃ t, Steps (clightModel p rt) (Clight1FunctionEntry p rt)
      (.executing fn fn.body .stop locals temps entered) t (.returning v .stop final) := by
    rw [ready.body]
    simp only [Site.body, suffix, abi] at first ⊢
    exact ⟨_, .cons .label <| .cons .sequence <| .cons .sequence <| first.trans <|
      .cons .skipSequence <| .cons (.assign (.local found)
        Tactic.ClightSteps.EvalExpr.temp_set_self rfl set) <|
      .cons .skipSequence <| .cons .sequence <| .cons .sequence <| .cons .sequence <|
      .cons .skipSequence steps⟩
  obtain ⟨_, bodySteps⟩ := bodyRun
  exact ⟨v, final, _, holds, .cons (.internalFunction entry) bodySteps⟩

/-- Realize an arbitrary integer, possibly a heap object, while preserving
the memory of the stored operand. The latter is independent of the argument. -/
noncomputable def inputs (init : ∃ t, Installed p s payload t) (x : Int) :
    Inputs Unit (ClightCall p (chosenBase p MpzGhost.ofExtent)) where
  Rep _ call := Installed p s payload call.memory ∧
    Args int MpzGhost.ofExtent call.memory call.arguments [x]
  covers _ := by
    obtain ⟨t, statics, reserved, allocation, name, initial, memory, warm, member, stored,
      initialized, frontier, loaded⟩ := init
    obtain ⟨after, vs, ext, reads⟩ := covers int extent [x] t
    exact ⟨⟨vs, after, .stop⟩, ⟨statics, reserved, allocation, name, initial, memory,
      warm, member, stored, initialized, frontier, loaded.trans ext⟩, reads⟩

variable {i : Closing.Input} {B : Type} {fs : List Clight.Ident}
  {ids : OnceHeaderClight.Identifiers}

/-- The selected Clight program terminates with exactly the source answer
in every admitted memory, including calls with heap inputs or results. -/
def Computes (i : Closing.Input) (s : Site) (payload : Nat)
    (init : ∃ t, Installed i.program s payload t) (x : Int)
    (view : B → Int) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs init x).atCalls (fun _ _ h => h))
    ((DirectCall.projected (output int MpzGhost.ofExtent) view inj).outputs i.program rt) (fun _ => result)

/-- Apply a checked integer operation to the argument and a tagged constant.
There is no bound on the argument, any intermediate result, or the answer. -/
theorem signed (k : IntArithClight.Kind)
    (member : EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program (i.identifier :: fs) = true)
    (ready : Ready i.program i.function (IntArithRun.lp64Function k) s ids)
    (abi : functionType (IntArithRun.lp64Function k) =
      .function [ptr, ptr] ptr Clight.defaultCallingConvention)
    (slice : IntArithRun.SliceCore i.program k) (c : Int) (small : IntSmall c)
    (init : ∃ t, Installed i.program s (intPayload c) t)
    (x : Int) (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : (IntArithRun.intOp k).eval [x, c] = some (view result)) :
    Computes i s (intPayload c) init x view inj result := by
  refine DirectCall.total member closed (inputs init x) (fun _ _ h => h)
    (DirectCall.projected (output int MpzGhost.ofExtent) view inj) result ?_
  rintro ⟨vs, m, continuation⟩ ⟨installed, reads⟩
  change Args int MpzGhost.ofExtent m vs [x] at reads
  cases reads with
  | @cons a _ rest _ left tail =>
    cases tail
    have right : Numbers.Reads int MpzGhost.ofExtent m (.long (taggedWord (intPayload c))) c :=
      ⟨Contract.IntArith.intOf_tagged MpzGhost.ofExtent m small, fun _ _ h => nomatch h⟩
    exact execute (a := a) ready abi installed
      (Contract.NatComparison.cast_of_read (c := .intEq) left.value)
      (fun _ => Arithmetic.signedOutcome k slice eqn (.cons left (.cons right .nil)))

end CertiLean.EmitC.StoredCall
