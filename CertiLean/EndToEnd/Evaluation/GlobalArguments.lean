/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArgumentSetup

/-!
# Direct calls with prepared arguments

The full Clight body is recovered from its call and assignment sequence.
The call may consume any of the operands, including fresh closures, while
its effect on the caller's local variables is excluded by the frame rule.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Global Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd Source.Claim RuntimeRefinement

variable {i : Closing.Input} {rt : Interface} {xs : List Value} {m : Memory.State}

/-- Recover a candidate for the code pointer. The proof of `Load.Verified`
checks the lookup again, including whether the definition is present. -/
noncomputable def Load.candidate (i : Closing.Input) (id : Clight.Ident) : Clight.Fundef :=
  match lookupKey id.toNat i.program.input.definitions with
  | some (.function f) => f
  | _ => .internal i.function

/-- Match a single allocation or global load. `Prepared.shape` checks the
full reconstruction, including the literal arity and closure size. -/
noncomputable def Load.inspect (i : Closing.Input) (start : Clight.Ident)
    (op : Option Lean.Name) (tail : Clight.Statement) : Option Load := do
  match op with
  | none =>
    if let .sequence (.sequence (.sequence .skip (.call (some tmp) _
        [.addressOf (.variable slot _) _, .addressOf (.variable cell _) _, .variable init _]))
        (.assign (.variable dst _) _)) _ := tail then
      return ⟨dst, slot, .once tmp cell init (Load.candidate i init)⟩
    let r ← GroundLoad.inspect { i.function with body := .label start tail }
    return ⟨r.dst, r.global, .global r.cast⟩
  | some name =>
    let .sequence (.sequence (.sequence .skip
      (.call (some tmp) _ [.cast (.variable callee _) _, _, _]))
      (.assign (.variable dst _) _)) _ := tail | none
    let arity := ((i.resolved.functions.lookup name).map (·.signature.params.size)).getD 0
    return ⟨dst, callee, .closure name tmp (Load.candidate i callee) arity⟩

/-- After stripping the prefix exactly one result local must remain. -/
noncomputable def Load.peel (i : Closing.Input) (start : Clight.Ident) :
    List (Option Lean.Name) → List (Clight.Ident × Clight.CType) → Clight.Statement →
      Option (Layout × List Load)
  | [], vars, tail => do
    let l ← DirectCall.inspect { i.function with
      variables := vars
      temporaries := i.function.temporaries.take 1
      body := .label start tail }
    return (l, [])
  | op :: ops, _ :: vars, tail => do
    let .sequence _ next := tail | none
    let r ← inspect i start op tail
    let (l, rs) ← Load.peel i start ops vars next
    return (l, r :: rs)
  | _, _, _ => none

/-- The call and all operands prepared for it, in execution order. -/
noncomputable def prepared? (i : Closing.Input) (ops : List (Option Lean.Name)) :
    Option (Layout × List Load) := do
  let .label start tail := i.function.body | none
  Load.peel i start ops i.function.variables tail

/-- Operand indices address prepared values followed by the original
parameters. Each assignment prepends its destination to this list. -/
def Layout.extended (l : Layout) (ls : List Load) : Layout :=
  { l with parameters := (ls.map (fun v => (v.dst, object))).reverse ++ l.parameters }

/-- A checked sequence of loads and allocations terminates in the ordinary
direct-call wrapper. Its result variable follows the prefix locals. -/
def Layout.loaded (l : Layout) (ls : List Load) : Clight.Function :=
  { l.prepared object (signature l.operands) (arguments l.operands)
      .skip (ls.filterMap Load.temp?).reverse (ls.map Load.statement) with
    variables := ls.map (fun v => (v.dst, object)) ++ [(l.dst, object)] }

/-- All checks are on the actual function, including the untouched
assignment, return and unshadowed target. -/
structure Prepared (i : Closing.Input) (l : Layout) (ls : List Load)
    {n : Nat} (s : Slots n) (target : Clight.Fundef) (helpers : List Clight.Ident) : Prop where
  shape : i.function = l.loaded ls
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  absent : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  safe : Load.Safe i i.function.parameters ls
  slots : s.Matches (l.extended ls)
  defined : (l.callee, .function target) ∈ i.program.input.definitions
  abi : fundefType target = .function (signature l.operands) object Clight.defaultCallingConvention
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: helpers) = true

/-- The callee owns at most the preexisting heap and the fresh objects,
never the intervening blocks allocated to this wrapper's local variables. -/
def OutsideFrame (m initial : Memory.State) (b : Block) : Prop :=
  m.validBlock b ∨ ¬initial.validBlock b

/-- The callee sees precisely the selected operands. Its independent
execution contract can change the heap and allocate the returned object. -/
theorem Prepared.invoke {n : Nat} {s : Slots n} {target : Clight.Fundef}
    {l : Layout} {ls : List Load} {helpers : List Clight.Ident}
    {out : Memory.State → Value → Prop}
    (ok : Prepared i l ls s target helpers)
    (length : i.function.parameters.length = xs.length)
    (runtime : ∀ r ∈ ls, r.Supports i rt)
    (source : ∀ r ∈ ls, r.Ready i m)
    (run : ∀ initial body ws, m.PreservesExistingBlocks initial → m.PreservesExistingBlocks body →
      initial.PreservesBlocksOutside initial.validBlock body →
      List.Forall₂ (Load.Holds i m initial body) ls ws →
      ∃ vs, s.Selects (ws.reverse ++ xs) vs ∧
        (∀ v ∈ vs, CastedValue (clightModel i.program rt) object v) ∧
        ∃ exit result, body.PreservesBlocksOutside (OutsideFrame m initial) exit ∧
          CastedValue (clightModel i.program rt) object result ∧
          (∀ final, Leaves m initial exit final → out final result) ∧
          Resume i.program rt target vs body exit result) :
    ∃ final v, out final v ∧ ∃ tr,
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.calling (.internal i.function) xs .stop m) tr (.returning v .stop final) := by
  let p := i.program
  obtain ⟨locals, temps, initial, entry⟩ :=
    Laws.functionEntry_nonempty p rt i.function xs m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member))) length
  have fields := congrArg Clight.Function.variables ok.shape
  have sites : ∀ r ∈ ls, (r.dst, object) ∈ i.function.variables := by
    intro r mem
    rw [fields]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun v => (v.dst, object)) mem)
  have dst : (l.dst, object) ∈ i.function.parameters ++ i.function.variables := by
    rw [fields]
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  let dest := Clight.Expr.variable l.dst object
  let suffix := Clight.Statement.sequence
    (.sequence (.sequence .skip (l.call object (signature l.operands) (arguments l.operands)))
      (.assign dest (.tempVariable l.tmp object)))
    (.sequence .skip (.return (some dest)))
  have active := Memory.ActiveLocals.ofEntry entry
  obtain ⟨ws, body, after, frame, keep, held, available, _, pre⟩ :=
    Load.prepare ok.safe sites runtime source entry active (.refl _ _)
      (availableEntry entry) temps suffix
  obtain ⟨vs, selection, casted, call⟩ :=
    run initial body ws active.preserved frame.preserved keep held
  have params : i.function.parameters = l.parameters := congrArg Clight.Function.parameters ok.shape
  rw [params] at available
  have evaluated := Available.eval available after (Slots.passes ok.slots selection p rt) casted
  obtain ⟨final, result, _, post, _, steps⟩ := finishInFrame (l := l) (out := out) entry
    (.pointer _ _) (congrArg Clight.Function.returnType ok.shape).symm
    i.programCertificate.definitionNamesNodup ok.defined ok.absent ok.abi dst evaluated
    (fun h => active.allocated.blockValid h) (fun _ h => h) frame.allocated
    (frame.preserved.outside _) call
  suffices ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.executing i.function (l.loaded ls).body .stop locals temps initial) tr
      (.returning result .stop final) by
    obtain ⟨_, proof⟩ := this
    rw [← congrArg Clight.Function.body ok.shape] at proof
    exact ⟨final, result, post, _, .cons (.internalFunction entry) proof⟩
  exact ⟨_, .cons .label <| pre.trans <| .cons .sequence <| .cons .sequence <|
    .cons .sequence <| .cons .skipSequence steps⟩

end CertiLean.EmitC.DirectCall
