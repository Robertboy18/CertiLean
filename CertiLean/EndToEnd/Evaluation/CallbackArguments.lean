/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Independent
public import CertiLean.EndToEnd.Evaluation.CallArguments

/-!
# Preparing the arguments of a closure application

At an erased position the emitted C calls `lean_box(0)` and passes the
resulting temporary. Checked live operands still read their entry values
after these calls. The mask records positions in application order.
-/

@[expose] public section

namespace CertiLean.EmitC.Callback

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall

local notation "ctx" => LP64ClightContext.context

/-- Every erased argument is represented by the tagged zero. -/
def erased : Value := .long (taggedWord 0)

/-- Insert the erased arguments. Checked shapes ensure that live words
and the non-erased positions have the same length. -/
def expand : List Bool → List Value → List Value
  | [], _ => []
  | true :: rest, vs => erased :: expand rest vs
  | false :: rest, v :: vs => v :: expand rest vs
  | false :: _, [] => []

/-- An operand names a parameter or a temporary filled by `lean_box`. -/
inductive Operand where
  | param (id : Clight.Ident)
  | temp (id : Clight.Ident)

/-- The names read directly from the wrapper's parameters. -/
def live (ops : List Operand) : List Clight.Ident :=
  ops.filterMap fun | .param x => some x | .temp _ => none

/-- The temporaries used for erased arguments. -/
def boxes (ops : List Operand) : List Clight.Ident :=
  ops.filterMap fun | .param _ => none | .temp x => some x

/-- Record which operands have no source payload at runtime. -/
def mask (ops : List Operand) : List Bool :=
  ops.map fun | .param _ => false | .temp _ => true

/-- The actual Clight expressions in the application. -/
def terms (ops : List Operand) : List Clight.Expr :=
  ops.map fun | .param x => .variable x object | .temp x => .tempVariable x object

/-- Look past the leading increments. `Checked` verifies their exact targets,
operands and order against the entire unmodified function. -/
def afterRetains? : Nat → Clight.Statement → Option Clight.Statement
  | 0, s => some s
  | n + 1, .sequence _ k => afterRetains? n k
  | _, _ => none

/-- Look for a single call, keeping both kinds of operands. -/
def candidate (fn : Clight.Function) (kept : Nat) : Option (Layout × List Operand) := do
  let .label start rest := fn.body | none
  let body ← afterRetains? kept rest
  inspectWith { fn with body := .label start body } fun args => do
    let ops ← args.mapM fun
      | .variable x _ => some (Operand.param x)
      | .tempVariable x _ => some (.temp x)
      | _ => none
    return (live ops, ops)

/-- The internal `lean_box` function named by the LP64 header. -/
def boxId := LP64ClightContext.sourceIdentifier "lean_box"

/-- The compiler emits the literal in the signed 32-bit argument position
and converts it to the header's unsigned word type. -/
def box (t : Clight.Ident) : Clight.Statement :=
  .call (some t) (.variable boxId
    (.function [ScalarClight.uint64Type] object Clight.defaultCallingConvention))
    [emittedNatLiteralClightExpr ctx 0]

/-- Temporary declarations occur in reverse order of assignment. -/
def setup : List Clight.Ident → Clight.Statement
  | [] => .skip
  | t :: ts => .sequence (setup ts) (box t)

variable {i : Closing.Input} {rt : Interface} {locals : LocalEnvironment (clightModel i.program rt)}

/-- Each temporary used for an erased operand contains exactly the
word produced by the LP64 header. -/
def Ready (ts : List Clight.Ident) (temps : TempEnvironment (clightModel i.program rt)) : Prop :=
  ∀ t ∈ ts, temps t = some erased

/-- Replay all calls of `lean_box(0)`. They preserve the wrapper's frame
and all blocks that were present on entry. -/
theorem prepare (absent : locals.lookup boxId = none)
    (temps : TempEnvironment (clightModel i.program rt)) (m : Memory.State)
    (ts : List Clight.Ident) (k : Continuation (clightModel i.program rt)) :
    ∃ ready final tr, m.PreservesExistingBlocks final ∧ Ready (i := i) (rt := rt) ts ready ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (setup ts) k locals temps m) tr
        (.executing i.function .skip k locals ready final) := by
  induction ts generalizing k with
  | nil => exact ⟨temps, m, [], .refl _, by simp [Ready], .refl _⟩
  | cons t ts ih =>
    obtain ⟨mid, body, tr, preserved, done, steps⟩ := ih (.sequence (box t) k)
    obtain ⟨h⟩ := i.headerCertificates.2
    have id : boxId = h.inline.initializationIds.box :=
      Option.some.inj h.inline.initializationIdentifiers.boxIdentifier_eq
    have member := i.programCertificate.keepsHeader _ h.inline.boxMember
    rw [← id] at member
    have target := (Laws.globalEnvironment i.program rt body).resolveFunctionMember
      i.programCertificate.definitionNamesNodup member locals absent
    obtain ⟨exit, kept, call⟩ := Clight1.InitializationHeader.box_word_steps
      (program := i.program) (runtime := rt) ctx rfl h.inline.initializationIds 0 body
    have updated : Ready (i := i) (rt := rt) (t :: ts) (mid.set t erased) := by
      intro x hx
      unfold TempEnvironment.set
      split
      · rfl
      · next h => exact done x (List.mem_of_ne_of_mem h hx)
    exact ⟨mid.set t erased, exit, _, preserved.trans kept, updated,
      .cons .sequence <| steps.trans <| .cons .skipSequence <|
        .cons (.call (argumentTypes := [ScalarClight.uint64Type]) (resultType := object)
          (convention := Clight.defaultCallingConvention) rfl (target.evaluation mid)
          (.cons (evalEmittedNatLiteral _ _ _ _ _ _) rfl .nil) target.findFunction rfl) <|
          (call (.call (some t) i.function locals mid k)).trans (.single .returnState)⟩

/-- Interleave the already checked parameter reads and the boxed zeroes.
The two inductions advance together only on live operands. -/
theorem evaluate {ops : List Operand} {vs : List (clightModel i.program rt).Value} {body : Memory.State}
    {temps : TempEnvironment (clightModel i.program rt)}
    (args : EvalExprList (clightModel i.program rt) locals temps body
      (arguments (live ops)) (signature (live ops)) vs)
    (ready : Ready (i := i) (rt := rt) (boxes ops) temps) :
    EvalExprList (clightModel i.program rt) locals temps body (terms ops)
      (ops.map fun _ => object) (expand (mask ops) vs) := by
  induction ops generalizing vs with
  | nil =>
    change EvalExprList (clightModel i.program rt) locals temps body [] [] vs at args
    match args with
    | .nil => exact .nil
  | cons op os ih =>
    cases op with
    | temp t =>
      change Ready (i := i) (rt := rt) (t :: boxes os) temps at ready
      exact .cons (.temp (ready t List.mem_cons_self)) rfl
        (ih args (fun x h => ready x (List.mem_cons_of_mem t h)))
    | param x =>
      change EvalExprList (clightModel i.program rt) locals temps body
        (.variable x object :: arguments (live os))
        (object :: signature (live os)) vs at args
      match args with
      | .cons expr cast tail => exact .cons expr cast (ih tail ready)

end CertiLean.EmitC.Callback
