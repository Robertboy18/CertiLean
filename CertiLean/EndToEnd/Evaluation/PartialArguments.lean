/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallbackArguments
public import CertiLean.Simulation.Header.Inline.CallSiteFixed

/-!
# Setting the fixed arguments of a partial application

Each setter reads a parameter or boxes the erased argument. Only the fresh
closure is writable during the stores. In particular, captured arguments
can alias one another and all the caller's live objects keep their contents.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer

local notation "ctx" => LP64ClightContext.context

/-- The global name of the runtime setter. -/
def setId := LP64ClightContext.sourceIdentifier PartialApplicationHeaderClight.setterName

/-- Store the operand at a given fixed position. -/
def put (dst : Clight.Ident) (index : Nat) (arg : Clight.Expr) : Clight.Statement :=
  .call none (.variable setId (PartialApplicationHeaderClight.setterFunctionType ctx))
    [.variable dst object, emittedNatLiteralClightExpr ctx index, arg]

/-- The temporary for an erased argument is defined immediately before the setter. -/
def setter (dst : Clight.Ident) (index : Nat) : Operand → Clight.Statement
  | .param x => .sequence .skip (put dst index (.variable x object))
  | .temp x => .sequence (.sequence .skip (box x)) (put dst index (.tempVariable x object))

/-- The remaining setters and return statement. -/
def tail (dst : Clight.Ident) (index : Nat) : List Operand → Clight.Statement
  | [] => .sequence .skip (.return (some (.variable dst object)))
  | x :: xs => .sequence (setter dst index x) (tail dst (index + 1) xs)

variable {i : Closing.Input} {rt : Interface} {locals : LocalEnvironment (clightModel i.program rt)}
  {m start current : Memory.State} {code : Value} {arity count : Nat} {values : List Value}
  {var : Clight.Ident → Clight.CType → Option Value} {dst : Clight.Ident}

/-- During construction only the newly allocated block can change. The
local holding its address and all the arguments still have their values. -/
structure Building (i : Closing.Input) (rt : Interface)
    (locals : LocalEnvironment (clightModel i.program rt))
    (m start : Memory.State) (dst : Clight.Ident) (var : Clight.Ident → Clight.CType → Option Value)
    (code : Value) (arity count : Nat) (values : List Value) (current : Memory.State) : Prop where
  frame : OwnedFrameMemory i.program rt locals (· = start.nextBlock) m current var
  pointer : var dst object = some (.pointer start.nextBlock Offset.zero)
  construction : ClosureConstruction start code arity count values current

/-- A preserving call, such as boxing an erased argument, leaves all
slots and the current destination available. -/
theorem Building.preserved {later : Memory.State}
    (built : Building i rt locals m start dst var code arity count values current)
    (kept : current.PreservesExistingBlocks later) :
    Building i rt locals m start dst var code arity count values later := by
  obtain ⟨model, init, same, valid⟩ := built.construction
  exact ⟨built.frame.preserved (kept.outside _), built.pointer, model, init,
    same.trans (kept.agrees _ valid), kept.validBlock valid⟩

/-- One live parameter or one boxed zero. The store and readback use the
same object representation, including heap pointers. -/
def Supplies (var : Clight.Ident → Clight.CType → Option Value) : Operand → Value → Prop
  | .param id, v => var id object = some v
  | .temp _, v => v = erased

/-- Resolve a setter against its actual header signature and carry the
complete prefix of stored values through the runtime transition. -/
theorem Building.put {arg : Clight.Expr} {v : Value}
    {temps : TempEnvironment (clightModel i.program rt)}
    (built : Building i rt locals m start dst var code arity count values current)
    (layer : ClosureRuntimeLayer.Includes rt)
    (target : ExternalTarget i.program i.function setId (setterExternal ctx)
      (RuntimeHeaderClight.objectSetParameters ctx) .void Clight.defaultCallingConvention)
    (absent : locals setId = none) (fit : count < 2 ^ 16)
    (lt : values.length < count)
    (actual : EvalExpr (clightModel i.program rt) locals temps current arg v)
    (type : arg.typeOf = object)
    (cast : CastedValue (clightModel i.program rt) object v)
    (k : Continuation (clightModel i.program rt)) :
    ∃ stored tr, Building i rt locals m start dst var code arity count (values ++ [v]) stored ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (Partial.put dst values.length arg) k locals temps current) tr
        (.executing i.function .skip k locals temps stored) := by
  obtain ⟨stored, write⟩ : ∃ stored, current.store .int64 start.nextBlock
      (closureArgumentOffset values.length) v = some stored := by
    unfold Memory.State.store
    simp only [built.construction.argumentWritable lt, ↓reduceIte]
    exact ⟨_, rfl⟩
  have call := layer.setter lt fit built.construction.headerRead
    extractBitfield_closureHeaderWord built.construction.fixedCountRead write
  have kept : current.PreservesBlocksOutside (· = start.nextBlock) stored :=
    (Memory.State.PreservesBlocksOutside.refl _ _).store (.inr rfl) write
  have ptr := built.frame.evalVar temps _ _ _ built.pointer
  have index := emittedConstructorNaturalCast i.program rt values.length current
  rw [emittedConstructorNaturalValue_of_lt (by omega)] at index
  have args : EvalExprList (clightModel i.program rt) locals temps current
      [.variable dst object, emittedNatLiteralClightExpr ctx values.length, arg]
      (RuntimeHeaderClight.objectSetParameters ctx)
      [.pointer start.nextBlock Offset.zero, constructorNaturalValue values.length, v] := by
    exact .cons ptr rfl (.cons (evalEmittedNatLiteral _ _ _ _ _ _) index
      (.cons actual (by rw [type]; exact cast current) .nil))
  exact ⟨stored, _, ⟨built.frame.preserved kept, built.pointer, built.construction.store lt write⟩,
    target.callSteps (runtime := rt) (result := none) absent args call⟩

/-- The compiler inserts a boxing call precisely for erased slots. In
either case the next setter stores the value at this same position. -/
theorem Building.next {op : Operand} {v : Value}
    (built : Building i rt locals m start dst var code arity count values current)
    (layer : ClosureRuntimeLayer.Includes rt)
    (target : ExternalTarget i.program i.function setId (setterExternal ctx)
      (RuntimeHeaderClight.objectSetParameters ctx) .void Clight.defaultCallingConvention)
    (absent : locals setId = none) (boxAbsent : locals boxId = none)
    (fit : count < 2 ^ 16) (lt : values.length < count)
    (arg : Supplies var op v)
    (cast : CastedValue (clightModel i.program rt) object v)
    (temps : TempEnvironment (clightModel i.program rt))
    (k : Continuation (clightModel i.program rt)) :
    ∃ stored ready tr, Building i rt locals m start dst var code arity count (values ++ [v]) stored ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (setter dst values.length op) k locals temps current) tr
        (.executing i.function .skip k locals ready stored) := by
  cases op with
  | param x =>
    obtain ⟨stored, _, next, store⟩ := built.put layer target absent fit lt
      (built.frame.evalVar temps x object v arg) rfl cast k
    exact ⟨stored, temps, _, next, .cons .sequence <| .cons .skipSequence store⟩
  | temp x =>
    change v = erased at arg
    subst v
    let expr := Clight.Expr.tempVariable x object
    obtain ⟨ready, body, _, preserved, done, prep⟩ :=
      prepare (i := i) (rt := rt) boxAbsent temps current [x]
        (.sequence (Partial.put dst values.length expr) k)
    obtain ⟨stored, _, next, store⟩ := (built.preserved preserved).put (arg := expr)
      (temps := ready) layer target absent fit lt (.temp (done x List.mem_cons_self)) rfl cast k
    exact ⟨stored, ready, _, next, .cons .sequence <| prep.trans <| .cons .skipSequence store⟩

/-- Execute all remaining setters. The indexed invariant fixes the order
of arguments and prevents writing past the allocated fixed part. -/
theorem Building.fill {ops : List Operand} {vs : List Value}
    (built : Building i rt locals m start dst var code arity count values current)
    (layer : ClosureRuntimeLayer.Includes rt)
    (target : ExternalTarget i.program i.function setId (setterExternal ctx)
      (RuntimeHeaderClight.objectSetParameters ctx) .void Clight.defaultCallingConvention)
    (absent : locals setId = none) (boxAbsent : locals boxId = none)
    (fit : count < 2 ^ 16) (length : values.length + vs.length = count)
    (args : List.Forall₂ (Supplies var) ops vs)
    (cast : ∀ v ∈ vs, CastedValue (clightModel i.program rt) object v)
    (temps : TempEnvironment (clightModel i.program rt))
    (k : Continuation (clightModel i.program rt)) :
    ∃ stored ready tr, Building i rt locals m start dst var code arity count (values ++ vs) stored ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (tail dst values.length ops) k locals temps current) tr
        (.executing i.function (.return (some (.variable dst object))) k locals ready stored) := by
  induction args generalizing values current temps with
  | nil =>
    rw [List.append_nil]
    exact ⟨_, _, _, built, .cons .sequence (.single .skipSequence)⟩
  | @cons op v ops vs supplied _ ih =>
    simp only [List.length_cons] at length
    obtain ⟨_, next, _, updated, step⟩ := built.next layer target absent boxAbsent fit
      (by omega) supplied (cast _ List.mem_cons_self) temps
      (.sequence (tail dst (values.length + 1) ops) k)
    obtain ⟨stored, ready, _, last, rest⟩ := ih updated (by simp; omega)
      (fun _ h => cast _ (List.mem_cons_of_mem _ h)) next
    rw [List.append_assoc, List.singleton_append] at last
    simp only [List.length_append, List.length_singleton] at rest
    exact ⟨stored, ready, _, last, .cons .sequence <| step.trans <| .cons .skipSequence rest⟩

end CertiLean.EmitC.Partial
