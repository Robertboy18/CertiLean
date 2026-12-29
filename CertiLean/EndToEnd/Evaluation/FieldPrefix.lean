/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticFields

/-!
# Arithmetic after a sequence of getters

A field value, another parameter or a literal can supply any of the
three operands. The checked function and the source assignments share
the same local names.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Fields

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open NaturalOperands (Slot)
open DirectCall (Slots)

local notation "getter" => Program.GeneratedMainInlineHeader.identifiers.projection.objectGet

/-- The parameter supplying the fields, the optional other argument and
any literal before or between the two operations. -/
structure Caller where
  arg : Keep.Layout
  slots : List Slot
  param : Option Clight.Ident
  lit : Option Literal
  later : Option Literal
  layout : Layout

/-- Only the selected source positions require input representations. -/
def Caller.selection (q : Caller) : DirectCall.Layout :=
  { q.layout.selection with operands := q.arg.argument :: q.param.toList }

/-- Collect the actual projected values, in getter order. -/
def Caller.values (q : Caller) (ns : List Nat) (n : Nat) : Values :=
  ⟨q.slots.zip ns, n⟩

/-- The literal, when present, contributes its own destination and value. -/
def constants (lit : Option Literal) : List (Clight.Ident × Nat) :=
  lit.toList.map fun l => (l.dst, l.value.toNat)

/-- All words available before the first call. -/
def Caller.words (q : Caller) (v : Values) := v.words q.param ++ constants q.lit

/-- Check the presence of the literal by the shape and membership proofs. -/
def Caller.constant (q : Caller) := (q.lit.or q.later).elim 0 (fun l => l.value.toNat)

/-- The statement preceding the first arithmetic call. -/
def setup (lit : Option Literal) (tail : Clight.Statement) : Clight.Statement :=
  lit.elim tail (fun l => l.setup tail)

/-- The complete function, with the projections preceding the optional literal. -/
def Caller.function (q : Caller) (ty : Clight.CType) (tail : Clight.Statement) : Clight.Function :=
  let l := q.layout
  { returnType := ty
    callingConvention := Clight.defaultCallingConvention
    parameters := l.parameters
    variables := (q.slots.map fun s => (s.dst, object)) ++
      (q.lit.toList.map fun c => (c.dst, object)) ++ [(l.first.dst, object)] ++
      (q.later.toList.map fun c => (c.dst, object)) ++ [(l.second.dst, ty)]
    temporaries := [(l.second.tmp, ty)] ++ (q.later.toList.map fun c => (c.tmp, object)) ++
      [(l.first.tmp, object)] ++ (q.lit.toList.map fun c => (c.tmp, object)) ++
      (q.slots.reverse.map fun s => (s.tmp, object))
    body := .label l.start (NumberSlots.setup q.arg (setup q.lit
      (.sequence (OwnedNumber.instruction l.first l.left l.right) (setup q.later tail))) q.slots) }

/-- The complete variable list includes every getter destination. -/
theorem Caller.destinations (q : Caller) {fn : Clight.Function} (ty : Clight.CType)
    (tail : Clight.Statement) (shape : fn = q.function ty tail) :
    ∀ s ∈ q.slots, (s.dst, object) ∈ fn.parameters ++ fn.variables := by
  subst fn
  intro s h
  apply List.mem_append_right
  simp only [Caller.function, List.append_assoc]
  exact List.mem_append_left _ (List.mem_map_of_mem h)

/-- Recover only a candidate. The complete Clight function must agree
with the reconstruction, including all literal and getter arguments. -/
def inspect (fn : Clight.Function) (arg : Nat) (other : Option Nat) (indices : List Nat)
    (literal later reverse : Bool) : Option Caller := do
  let base ← Keep.inspect fn arg true
  let param ← match other with
    | none => pure none
    | some k => do pure (some (← fn.parameters[k]?).1)
  let (b, _) :: vs := fn.variables.reverse | none
  let (s, _) :: ts := fn.temporaries | none
  let .label start body := fn.body | none
  let mut rest := body
  for _ in indices do
    let .sequence _ more := rest | none
    rest := more
  let (late, vs, ts) ← if later then do
      let (x, _) :: vars := vs | none
      let (y, _) :: temps := ts | none
      pure (some (y, x), vars, temps)
    else pure (none, vs, ts)
  let (a, _) :: vs := vs | none
  let (t, _) :: ts := ts | none
  let (lit, vars, temps, tail) ← if literal then do
      let (x, _) :: vars := vs | none
      let (y, _) :: temps := ts | none
      let .sequence (.sequence (.sequence _ (.call _ _ [.constInt n _])) _) tail := rest | none
      pure (some (Literal.mk y x n), vars, temps, tail)
    else pure (none, vs, ts, rest)
  guard (indices.length == vars.length && indices.length == temps.length)
  let fields ← (indices.zip (vars.reverse.zip temps.reverse)).mapM fun (k, (x, _), (t, _)) => do
    if h : k < 256 then return Slot.mk t x ⟨k, h⟩
    none
  let .sequence fst tail := tail | none
  let (next, tail) ← match late with
    | some (y, x) => do
      let .sequence (.sequence (.sequence _ (.call _ _ [.constInt n _])) _) more := tail | none
      pure (some (Literal.mk y x n), more)
    | none => pure (none, tail)
  let .sequence snd (.sequence release _) := tail | none
  let .sequence (.sequence _ (.call _ (.variable c _) [.variable x _, .variable y _])) _ := fst
    | none
  let .sequence (.sequence _ (.call _ (.variable k _) [.variable u _, .variable v _])) _ := snd
    | none
  let .sequence _ (.call _ (.variable dec _) _) := release | none
  let layout : Layout :=
    ⟨fn.parameters, start, x, y, if reverse then u else v, ⟨c, t, a⟩, ⟨k, s, b⟩, reverse, dec⟩
  return ⟨base, fields, param, lit, next, layout⟩

/-- Literal assignment cannot overwrite a local holding another input. -/
def Ready (fn : Clight.Function) (names : List Clight.Ident) : Option Literal → Prop
  | none => True
  | some l => LiteralSite fn l ∧ l.dst ∉ names

/-- A literal between the calls contributes precisely the last operand. -/
def Last (words : List (Clight.Ident × Nat)) (x : Clight.Ident) (n : Nat) :
    Option Literal → Prop
  | none => (x, n) ∈ words
  | some lit => x = lit.dst ∧ n = lit.value.toNat

/-- Only the new literal assignment needs another checked call site. -/
def Later (fn : Clight.Function) : Option Literal → Prop
  | none => True
  | some lit => LiteralSite fn lit

/-- All call sites, the initial projections and the protection of the
last operand against the first assignment. -/
structure Checked (i : Closing.Input) (q : Caller) (s : Slots (count q.param))
    (ty : Clight.CType) (tail : Clight.Statement) (k : NatArithClight.Kind)
    (fs : List Clight.Ident) : Prop where
  shape : i.function = q.function ty tail
  distinct : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup
  byval : (i.function.parameters.map Prod.snd).all byValue = true
  slots : s.Matches q.selection
  inline : i.inlineClosure = true
  absent : getter ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  getters : NumberSlots.Valid i.function q.arg q.slots
  outside : Outside q.param q.slots
  literal : Ready i.function (q.slots.map Slot.dst ++ q.param.toList) q.lit
  later : Later i.function q.later
  saved : q.layout.other ≠ q.layout.first.dst
  first : OwnedNumber.Site i.program i.function q.layout.first (NatArithRun.lp64Function k)
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

/-- Each arithmetic operand must equal a value at the indicated local.
Distinct field slots ensure that the input relation covers every tuple. -/
structure Assignment (q : Caller) (v : Values) (a b c : Nat) : Prop where
  fields : v.reads.map NumberSlots.Field.slot = q.slots
  distinct : (v.reads.map (·.slot.field)).Nodup
  left : (q.layout.left, a) ∈ q.words v
  right : (q.layout.right, b) ∈ q.words v
  other : Last (q.words v) q.layout.other c q.later

variable {i : Closing.Input} {d : DigitTable}
  {locals : LocalEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
  {ts : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
  {xs : List Value} {m initial t : Memory.State} {tail : Clight.Statement}

/-- Introduce the literal when needed, keeping all existing operands. -/
theorem literal {lit : Option Literal} {words : List (Clight.Ident × Nat)}
    (ok : Ready i.function (words.map Prod.fst) lit)
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program d.ghost)
      i.function xs m locals ts initial)
    (frame : Memory.ActiveLocals i.program (chosenBase i.program d.ghost) locals m t)
    (available : Available i.program d locals m t words)
    (latest : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))) :
    let rt := chosenBase i.program d.ghost
    ∃ u temps, t.nextBlock.toNat ≤ u.nextBlock.toNat ∧
      Memory.ActiveLocals i.program rt locals m u ∧
      Available i.program d locals m u (words ++ constants lit) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (setup lit tail) .stop locals latest t) tr
        (.executing i.function tail .stop locals temps u) := by
  cases lit with
  | none =>
    refine ⟨_, latest, Nat.le_refl _, frame, ?_, _, .refl _⟩
    intro x n h
    exact available (by simpa [constants] using h)
  | some lit =>
    obtain ⟨site, fresh⟩ := ok
    obtain ⟨u, w, written, run⟩ := site.run (i := i) entry frame latest
    refine ⟨u, _, written.next, written.frame, ?_, run tail⟩
    intro x n mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨v, read, num⟩ := available h
      have ne : x ≠ lit.dst := by
        intro eq
        apply fresh
        rw [← eq]
        exact List.mem_map_of_mem (f := Prod.fst) h
      exact ⟨v, written.keep ne read, num⟩
    · have eq : (x, n) = (lit.dst, lit.value.toNat) := List.mem_singleton.mp h
      cases eq
      have small : lit.value.toNat < Source.Model.bound := by
        have fits := lit.value.toNat_lt
        change lit.value.toNat < 2 ^ 63
        omega
      exact ⟨_, written.read, LiteralOperands.small ⟨written.value, written.fresh.live⟩ small m⟩

end CertiLean.EmitC.ArithmeticChain.Fields
