/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.ObjectIndexTotal
public import CertiLean.EndToEnd.EntryCheck
public import CertiLean.Contract.Rows.Inline.Counts

/-!
# Retaining a parameter and returning it

Check the complete Clight body of a wrapper that increments a reference
count and returns the same object. The parameter can be at any position.
-/

@[expose] public section

namespace CertiLean.EmitC.Keep

open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline (Retains)
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

local notation "ctx" => LP64ClightContext.context
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The parameters surrounding the object need only be passed by value.
Their contents play no role in the call. -/
structure Layout where
  before : List (Clight.Ident × Clight.CType)
  argument : Clight.Ident
  after : List (Clight.Ident × Clight.CType)
  start : Clight.Ident
  check : Bool

/-- The checked operation tests for immediate values. -/
def Layout.inc (c : Layout) := if c.check then "lean_inc" else "lean_inc_ref"

/-- The external function reached by the wrapper. -/
def Layout.external (c : Layout) := RefCountRuntimeLayer.unaryExternal ctx c.inc

/-- The exact declaration that must occur in the program. -/
def Layout.entry (c : Layout) : Clight.Ident × Clight.GlobDef :=
  (cName c.inc, .function (.external c.external [object] .void Clight.defaultCallingConvention))

/-- The full body, including the local variable read after the increment. -/
def Layout.function (c : Layout) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := c.before ++ (c.argument, object) :: c.after
  variables := []
  temporaries := []
  body :=
    let x := Clight.Expr.variable c.argument object
    .label c.start <| .sequence
      (.sequence .skip (.call none (.variable (cName c.inc)
        (.function [object] .void Clight.defaultCallingConvention)) [x]))
      (.sequence .skip (.return (some x)))

/-- No parameter shadows the increment operation. -/
def Layout.Matches (c : Layout) (fn : Clight.Function) : Prop :=
  fn = c.function ∧ (fn.parameters.map Prod.fst).Nodup ∧
    cName c.inc ∉ fn.parameters.map Prod.fst ∧ (fn.parameters.map Prod.snd).all byValue = true

/-- Position in the argument list, without a restriction on subsequent arguments. -/
theorem middle {model : Model} {before : List (Clight.Ident × Clight.CType)}
    {front : List model.Value} (len : before.length = front.length)
    (x : Clight.Ident) (v : model.Value)
    (after : List (Clight.Ident × Clight.CType)) (back : List model.Value) :
    ParameterValueMember (model := model) x object v
      (before ++ (x, object) :: after) (front ++ v :: back) := by
  induction before generalizing front with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len.symm
    exact .head _ _
  | cons h t ih =>
    cases front with
    | nil => cases len
    | cons y ys => exact .tail _ _ _ (ih (Nat.succ.inj len))

/-- Every matching body takes the path through exactly one count operation.
The count may change in memory. The local holding the pointer is fresh,
so the second read returns exactly the same pointer, even with aliases. -/
theorem executes {p : CheckedProgram} {rt : Interface} {c : Layout} {fn : Clight.Function}
    (matchesBody : c.Matches fn)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (included : c.entry ∈ p.input.definitions) (layer : RefCountRuntimeLayer.Includes rt)
    {m out : Memory.State} {v : Value}
    (retains : Retains m v out) (heap : c.check = false → ∃ b, v = .pointer b Offset.zero)
    (front back : List Value) (left : c.before.length = front.length)
    (right : c.after.length = back.length) :
    ∃ final, out.PreservesExistingBlocks final ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (front ++ v :: back) .stop m) tr
        (.returning v .stop final) := by
  obtain ⟨rfl, distinct, absent, byval⟩ := matchesBody
  let fn := c.function
  let args := front ++ v :: back
  have nodup : ((fn.parameters ++ fn.variables).map Prod.fst).Nodup := by
    rw [show fn.variables = [] from rfl, List.append_nil]
    exact distinct
  obtain ⟨locals, temps, body, call⟩ := Laws.functionEntry_nonempty p rt fn args m nodup
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem member)))
    (by simp [fn, Layout.function, args, left, right])
  obtain ⟨block, arg, loaded⟩ := call.parameterDereference (Laws.assignmentSeparation p rt)
    (Memory.functionEntry_localBlocksInjective p rt call)
    (middle (model := clightModel p rt) left c.argument v c.after back)
    ((Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) retains.casts)
  have frame := Memory.ActiveLocals.ofEntry call
  have update := retains.updates layer c.check heap
  obtain ⟨_, exit, kept, others, changed⟩ := update.run body frame.preserved
  have outside : ∀ {x b t}, locals.lookup x = some (b, t) → ¬ m.validBlock b :=
    fun lookup valid =>
      Laws.functionEntryPreexistingBlockDistinctFromLocals p rt call valid lookup rfl
  have same := others.agrees block (frame.allocated.blockValid arg) (outside arg)
  have localRead : (clightModel p rt).dereference object exit block
      (clightModel p rt).zeroOffset (clightModel p rt).fullBitfield v :=
    (same.load .int64 0).symm.trans loaded
  obtain ⟨final, free⟩ :=
    (frame.allocated.ofPreservesBlocksOutside others outside).freeLocalsExists
      (Memory.functionEntry_localBlocksInjective p rt call)
  have target : ExternalTarget p fn (cName c.inc) c.external [object] .void
      Clight.defaultCallingConvention := by
    refine ⟨names, included, ?_⟩
    rw [show fn.variables = [] from rfl, List.append_nil]
    exact absent
  have passed : EvalExprList (clightModel p rt) locals temps body
      [.variable c.argument object] [object] [v] :=
    .cons (.lvalue (.local arg) loaded) (retains.casts body) .nil
  have fresh := Memory.functionEntry_blocksOfLocalsFresh p rt call
  refine ⟨final, kept.freeList ?_ free, ?_⟩
  · intro range member
    unfold Memory.State.validBlock
    rw [update.frontier]
    exact fresh _ member
  · exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ call <|
      .cons .label <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
        (target.callSteps (call.localAbsent target.absent) passed changed).trans <|
          .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
            .single (.returnSome (.lvalue (.local arg) localRead) (retains.casts exit) free)⟩

open ObjectIndexTarget (CallGraph)

/-- Extract the identifiers and the two parameter lists from the generated
caller. This only proposes a layout. Its full body must pass `Layout.Matches`. -/
def inspect (fn : Clight.Function) (index : Nat) (check : Bool) : Option Layout := do
  let some (arg, _) := fn.parameters[index]? | none
  let .label start _ := fn.body | none
  return ⟨fn.parameters.take index, arg, fn.parameters.drop (index + 1), start, check⟩

/-- Check the one-node call graph with the dispatcher. There are no
hypotheses about the other functions in the translation unit. -/
theorem callGraph {i : Closing.Input} {c : Layout}
    (entry : EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program [i.identifier] = true)
    (checked : calledExternalsCheckKey i.program [i.identifier] [c.external] = true) :
    CallGraph i.program i.function := by
  have names := i.programCertificate.definitionNamesNodup
  refine ⟨_, _, _, externalCallsClosed_of_callsClosedCheck names
    (callsClosedCheck_of_key closed), ?_, i.identifier, List.mem_cons_self,
    lookup_of_lookupKey (ObjectIndex.lookupKey_of_member names
      (i.function_mem (of_decide_eq_true entry)))⟩
  intro external _ _ _ _ _ _ _ _ called left right
  have ext : external = c.external := List.mem_singleton.mp
    (mem_of_calledExternalsCheck (calledExternalsCheck_of_key checked) called)
  have payload : RefCountRuntimeLayer.Payload external := by
    rw [ext, Layout.external, Layout.inc]
    split
    · exact .inl rfl
    · exact .inr (.inl rfl)
  exact externalsFunctional_dispatcher i.program i.program (.inl payload) left right

/-- The argument word supports an increment. The unchecked variant requires
a pointer. The checked variant accepts tagged immediate values too. -/
def Valid (check : Bool) (m : Memory.State) (v : Value) : Prop :=
  (∃ out, Retains m v out) ∧ (check = false → ∃ b, v = .pointer b Offset.zero)

/-- Fix an initial memory and a single word. The other arguments may be
arbitrary, including aliases of the object. -/
def inputs (p : CheckedProgram) (c : Layout) (m : Memory.State) (v : Value) :
    Inputs Unit (ClightCall p (dispatcher p)) where
  Rep _ x := ∃ front back,
    x.arguments = front ++ v :: back ∧ c.before.length = front.length ∧
    c.after.length = back.length ∧ x.memory = m
  covers _ := by
    let front := List.replicate c.before.length (Value.long 1)
    let back := List.replicate c.after.length (Value.long 1)
    exact ⟨⟨front ++ v :: back, m, .stop⟩, front, back, rfl,
      (List.length_replicate ..).symm, (List.length_replicate ..).symm, rfl⟩

/-- The returned word is exact. The final heap agrees with the original
one after one retain, including at all aliases. -/
def outputs (p : CheckedProgram) :
    Outputs (ClightCall p (dispatcher p)) Value (Value × Memory.State) where
  Rep x v y := y.1 = v ∧ ∃ out, Retains x.memory v out ∧ out.PreservesExistingBlocks y.2
  distinguishes _ _ _ _ h g := h.1.symm.trans g.1

/-- All runs return the given input word and perform its ownership update. -/
def Returns (i : Closing.Input) (c : Layout) : Prop :=
  ∀ (m : Memory.State) (v : Value), Valid c.check m v →
    TotalCorrect (clightMemorySystem i.program (dispatcher i.program) i.function)
      ((inputs i.program c m v).atCalls fun _ _ h => h)
      (outputs i.program) (fun _ => v)

/-- Close the graph at the dispatcher once, independently of the source
type, the payload and the representation of the object. -/
theorem returns (i : Closing.Input) (c : Layout)
    (layout : c.Matches i.function)
    (entry : EntryCheck.memberCheck i = true)
    (included : lookupKey c.entry.1.toNat i.program.input.definitions = some c.entry.2)
    (closed : callsClosedCheckKey i.program [i.identifier] = true)
    (checked : calledExternalsCheckKey i.program [i.identifier] [c.external] = true) :
    Returns i c := by
  rintro m v ⟨⟨out, retained⟩, heap⟩
  obtain ⟨S, E, callee, graph, functional, member⟩ := callGraph entry closed checked
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed graph functional
      member hx.2) ?_
  rintro _ x ⟨⟨front, back, args, left, right, rfl⟩, hk⟩
  obtain ⟨final, kept, tr, run⟩ :=
    executes layout i.programCertificate.definitionNamesNodup
      (mem_of_lookup (lookup_of_lookupKey included))
      (dataRuntimeIncludes_dispatcher i.program).refCount retained heap front back left right
  rw [← args] at run
  exact ⟨(v, final), clightMemorySystem_ends_of_externalCallsSteps graph hk
    (.internal (.calling (continuation := .stop) member
      (Continuation.IsCall.callsWithinTo_self trivial))) run, rfl, out, retained, kept⟩

variable {B : Sort u} {X : Sort v}

/-- Every run terminates. Given any unambiguous encoding of the input
payload in the original heap, the returned word represents exactly the
Lean result in that encoding. This statement also applies to dependent
results and types in higher universes, without imposing a global encoding
of an arbitrarily large type into one machine word. -/
def Computes (i : Closing.Input) (c : Layout) (payload : X) (view : B → X) (result : B) : Prop :=
  Returns i c ∧
  ∀ (m : Memory.State) (v : Value), Valid c.check m v →
    ∀ x, ((inputs i.program c m v).atCalls fun _ _ h => h).Rep () x →
    ∀ y, (clightMemorySystem i.program (dispatcher i.program) i.function).Run x y →
    ∀ rep : X → Value → Prop, (∀ a b w, rep a w → rep b w → a = b) →
      rep payload v → ∀ b, rep (view b) y.1 ↔ b = result

/-- A source equation equates the output payload to the input payload.
Injectivity ensures this observation determines the entire result.
The representation can be chosen for the actual heap at each call. -/
theorem total {i : Closing.Input} {c : Layout} (run : Returns i c)
    (payload : X) (view : B → X) (inj : Function.Injective view)
    (result : B) (agree : view result = payload) :
    Computes i c payload view result := by
  refine ⟨run, ?_⟩
  intro m v valid x hx y hy rep unique input b
  rw [((run m v valid).partialCorrect () x hx y hy).1]
  constructor
  · exact fun out => inj ((unique _ _ _ out input).trans agree.symm)
  · rintro rfl
    rwa [agree]

/-- Retaining a word can implement a state action. Read the value through
the ordinary payload representation. The source equation independently
accounts for the final world token, which the C result omits. -/
theorem state {i : Closing.Input} {c : Layout} {α σ : Type} (run : Returns i c)
    (payload : α) (token : ST.Internal.Void σ) (result : ST.Out σ α)
    (agree : result = ⟨payload, token⟩) :
    Computes i c payload id result.val ∧ result.state = token := by
  subst result
  exact ⟨total run payload id Function.injective_id payload rfl, rfl⟩

/-- A quotient reads back the class of the original payload. Representatives
need only determine a class; the representation can depend on the heap. -/
def RepresentsClass {X : Sort u} (r : X → X → Prop)
    (rep : X → Value → Prop) (q : Quot r) (v : Value) : Prop :=
  ∃ a, rep a v ∧ Quot.mk r a = q

/-- Read a retained representative through the quotient map. The heap
representation need only determine a class. A structure around the
quotient is recovered by its injective projection. -/
theorem quotient {i : Closing.Input} {c : Layout} (run : Returns i c)
    {X : Sort u} (r : X → X → Prop) (a : X)
    {B : Sort v} (view : B → Quot r) (inj : Function.Injective view)
    (result : B) (agree : view result = Quot.mk r a) :
    Returns i c ∧
    ∀ (m : Memory.State) (v : Value), Valid c.check m v →
      ∀ x, ((inputs i.program c m v).atCalls fun _ _ h => h).Rep () x →
      ∀ y, (clightMemorySystem i.program (dispatcher i.program) i.function).Run x y →
      ∀ rep : X → Value → Prop, (∀ a b w, rep a w → rep b w → Quot.mk r a = Quot.mk r b) →
        rep a v → ∀ b, RepresentsClass r rep (view b) y.1 ↔ b = result := by
  refine ⟨run, ?_⟩
  intro m v valid x hx y hy rep unique input
  apply (total run _ view inj result agree).2 m v valid x hx y hy (RepresentsClass r rep)
  · rintro _ _ w ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact unique _ _ _ hz hz'
  · exact ⟨a, input, rfl⟩

/-- Retention preserves a payload through an index change and any
injective readback. No transport operation occurs at runtime. -/
theorem transport {i : Closing.Input} {c : Layout} (run : Returns i c)
    {A X : Sort u} {B : Sort v} (x : X) (view : B → A) (inj : Function.Injective view)
    (result : B) (same : HEq (view result) x) :
    Computes i c x (fun y => cast (type_eq_of_heq same) (view y)) result := by
  cases same
  exact total run _ view inj result rfl

end CertiLean.EmitC.Keep
