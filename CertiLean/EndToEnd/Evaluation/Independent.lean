/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.DirectCall
public import CertiLean.EndToEnd.Evaluation.ObjectTest
public import CertiLean.Runtime.Header.Inline.Original.Box
public import CertiLean.Simulation.Concrete.UnsignedToNat
public import CertiLean.Simulation.Claim.TotalNat

/-! # Direct calls independent of the caller's parameters

The checked C wrapper supplies its own arguments. Its caller can pass any
values of the right arity, even when the Lean result type depends on them.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

/-- Lift the callee's execution through a checked call, local assignment and
return. No assumption about the incoming heap or values is required. -/
theorem independent {p : CheckedProgram} {rt : Interface} {l : Layout} {fn g : Clight.Function}
    {types : List Clight.CType} {args : List Clight.Expr} {ty : Clight.CType}
    {vs : List Value} {v : Value}
    (shape : l.Check ty types args fn) (byVal : ByValueType ty)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function (.internal g)) ∈ p.input.definitions)
    (abi : fundefType (.internal g) = .function types ty Clight.defaultCallingConvention)
    (eval : ∀ locals temps body,
      EvalExprList (clightModel p rt) locals temps body args types vs)
    (run : Computes p rt g vs v) (cast : CastedValue (clightModel p rt) ty v)
    (xs : List Value) (length : l.parameters.length = xs.length) (m : Memory.State) :
    ∃ tr final, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.calling (.internal fn) xs .stop m) tr (.returning v .stop final) := by
  obtain ⟨final, _, _, rfl, tr, steps⟩ := executesWith
    (out := fun _ w => w = v) (owned := fun _ => False) (m := m)
    shape byVal names defined abi length (fun _ => eval _ _ _) (fun _ h => h.elim)
    (fun body _ => by
      obtain ⟨exit, kept, steps⟩ := run body
      refine ⟨exit, v, kept.outside _, cast, fun _ _ => rfl, ?_⟩
      intro caller tmp locals temps k
      obtain ⟨_, call⟩ := steps (.call (some tmp) caller locals temps k)
      exact ⟨_, call.trans (.single .returnState)⟩)
  exact ⟨tr, final, steps⟩

/-- Read the layout of the direct call. The equality in `Layout.Check`
validates every part of the body, including the argument and return. -/
def inspectIndependent (fn : Clight.Function) : Option Layout := do
  let [(dst, _)] := fn.variables | none
  let [(tmp, _)] := fn.temporaries | none
  let .label start (.sequence (.sequence (.sequence _
    (.call _ (.variable callee _) _)) _) _) := fn.body | none
  return ⟨fn.parameters, [], callee, start, dst, tmp⟩

/-- Every argument list with the function's arity gives the same
value in every runtime, including in the presence of external functions. -/
def ReturnsValue (i : Closing.Input) (v : Value) : Prop :=
  ∀ (rt : Interface) (xs : List Value), i.function.parameters.length = xs.length →
    ∀ m, ∃ tr final, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
      (.calling (.internal i.function) xs .stop m) tr (.returning v .stop final)

/-- Use the actual header definition to evaluate an unsigned literal.
The wrapper itself is checked independently of the source result type. -/
theorem returnsIndex (i : Closing.Input) (l : Layout) (n : UInt32)
    (shape : l.Check object [RuntimeHeaderClight.uint32Type]
      [.constInt n RuntimeHeaderClight.uint32Type] i.function)
    (target : l.callee = LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat") :
    ReturnsValue i (.long (taggedWord n.toNat)) := by
  intro rt xs length m
  obtain ⟨h⟩ := i.headerCertificates.2
  have callee : l.callee = h.inline.literalIds.unsignedToNat :=
    target.trans (Option.some.inj h.inline.literalIdentifiers.unsignedToNatIdentifier_eq)
  have defined := i.programCertificate.keepsHeader _ h.inline.unsignedToNatMember
  rw [← callee] at defined
  have computes := Clight1Literal.literalUnsignedToNat_computes i.programCertificate
    i.program rfl h rt n
  rw [shape.1] at length
  exact independent shape (.pointer _ _) i.programCertificate.definitionNamesNodup defined
    (Clight1.LiteralHeader.unsignedToNatFunction_type _ _)
    (fun _ _ _ => .cons .constInt rfl .nil) computes (fun _ => rfl) xs length m

/-- Lift any fixed return word through a functional representation. -/
theorem ReturnsValue.total {i : Closing.Input} {v : Value} (run : ReturnsValue i v)
    {B : Type} (rep : B → Value → Prop) (functional : ∀ a b w, rep a w → rep b w → a = b)
    (b : B) (observed : rep b v) (rt : Interface) (xs : List Value)
    (length : i.function.parameters.length = xs.length) :
    TotalCorrect (clightSystem i.program rt i.function)
      (clightCallInputs i.program rt fun _ : Unit => xs)
      (clightValueOutputs i.program rt rep functional) (fun _ => b) := by
  apply totalCorrect_of_silentStopRuns
  intro _ m
  obtain ⟨tr, final, steps⟩ := run rt.silent xs length m
  exact ⟨_, tr, final, steps, observed⟩

/-- A tagged return proves total correctness for any source type with a
faithful numeric observation. The type can depend on the original arguments. -/
theorem totalIndex {i : Closing.Input} {n : Nat} (run : ReturnsValue i (.long (taggedWord n)))
    (small : n < 2 ^ 63) {B : Type} (index : B → Nat) (inj : Function.Injective index)
    (result : B) (agree : index result = n)
    (rt : Interface) (xs : List Value) (length : i.function.parameters.length = xs.length) :
    TotalCorrect (clightSystem i.program rt i.function)
      (clightCallInputs i.program rt fun _ : Unit => xs)
      (clightValueOutputs i.program rt (fun b => MemRep.nat.holds Memory.empty (index b))
        (fun _ _ v h k => inj (MemRep.nat.functional Memory.empty _ _ v h k)))
      (fun _ => result) := by
  refine run.total _ _ result ?_ rt xs length
  rw [agree]
  exact ⟨small, rfl⟩

/-- A nullary constructor is returned through the real LP64 `lean_box`.
The argument cast is checked against the literal emitted by Lean. -/
theorem returnsBox (i : Closing.Input) (l : Layout) (n : Nat)
    (shape : l.Check object [ScalarClight.uint64Type]
      [emittedNatLiteralClightExpr LP64ClightContext.context n] i.function)
    (target : l.callee = LP64ClightContext.sourceIdentifier "lean_box")
    (cast : ∀ (rt : Interface) (m : Memory.State),
      (clightModel i.program rt).cast
        (emittedNatLiteralValue (clightModel i.program rt) LP64ClightContext.context n)
        (emittedNatLiteralClightExpr LP64ClightContext.context n).typeOf
        ScalarClight.uint64Type m = some (.long (UInt64.ofNat n)))
    (small : n < 2 ^ 63) : ReturnsValue i (.long (taggedWord n)) := by
  intro rt xs length m
  obtain ⟨h⟩ := i.headerCertificates.2
  have callee : l.callee = h.inline.initializationIds.box :=
    target.trans (Option.some.inj h.inline.initializationIdentifiers.boxIdentifier_eq)
  have defined := i.programCertificate.keepsHeader _ h.inline.boxMember
  rw [← callee] at defined
  have computes : Computes i.program rt
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context h.inline.initializationIds)
      [.long (UInt64.ofNat n)] (.long (taggedWord n)) := by
    intro initial
    obtain ⟨exit, kept, step⟩ := Clight1.InitializationHeader.box_word_steps
      (program := i.program) (runtime := rt) LP64ClightContext.context rfl
      h.inline.initializationIds (UInt64.ofNat n) initial
    have eq : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [eq] at step
    exact ⟨exit, kept, fun k => ⟨_, step k⟩⟩
  rw [shape.1] at length
  exact independent (g := Clight1.InitializationHeader.boxFunction LP64ClightContext.context
    h.inline.initializationIds) shape (.pointer _ _) i.programCertificate.definitionNamesNodup defined
    rfl
    (fun _ _ _ => .cons (evalEmittedNatLiteral _ _ _ _ _ _) (cast rt _) .nil)
    computes (fun _ => rfl) xs length m

/-- Read the label and the only local. The complete shape is checked
in the proof of the call, including its result type and the stored byte. -/
def inspectByte (fn : Clight.Function) : Option (Clight.Ident × Clight.Ident) := do
  let .label start _ := fn.body | none
  let [(dst, _)] := fn.variables | none
  return (start, dst)

/-- A function independent of the caller's arguments can assign a
Boolean tag to a local byte, then return that byte. This is the same
execution as a constant arm of a tag test, with no preceding test. -/
theorem returnsByte (i : Closing.Input) (answer : Bool) (start dst : Clight.Ident)
    (shape : i.function.body = .label start (TagTest.arm dst answer))
    (ret : i.function.returnType = ScalarClight.uint8Type)
    (vars : i.function.variables = [(dst, ScalarClight.uint8Type)])
    (names : ((i.function.parameters ++ i.function.variables).map Prod.fst).Nodup)
    (byval : (i.function.parameters.map Prod.snd).all byValue = true) :
    ReturnsValue i (.int answer.toUInt8.toUInt32) := by
  intro rt xs length m
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty i.program rt i.function xs m
    names (fun param mem => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem mem))) length
  obtain ⟨final, _, tr, steps⟩ := TagTest.arm_returns entry (Memory.ActiveLocals.ofEntry entry)
    ret dst answer (List.mem_append_right _ (by rw [vars]; exact .head _)) temps .stop
  refine ⟨rt.emptyTrace :: rt.emptyTrace :: tr, final, .cons (.internalFunction entry) ?_⟩
  rw [shape]
  exact .cons .label steps

/-- The byte returned by a scalar Boolean constructor has its exact ordinal. -/
def byteRep (n : Nat) (v : Value) : Prop :=
  ∃ w : UInt32, v = .int w ∧ w.toNat = n

/-- Integer readback is unambiguous at every byte value. -/
theorem byteRep_unique (n n' : Nat) (v : Value) (a : byteRep n v) (b : byteRep n' v) :
    n = n' := by
  obtain ⟨w, rfl, rfl⟩ := a
  obtain ⟨w', e, rfl⟩ := b
  cases e
  rfl

/-- A return word and the rule for decoding its constructor index. -/
structure Encoding (v : Value) (n : Nat) where
  rep : Nat → Value → Prop
  functional : ∀ a b w, rep a w → rep b w → a = b
  observed : rep n v

/-- Boxed ordinals use the runtime's immediate natural representation. -/
def Encoding.boxed (n : Nat) (small : n < 2 ^ 63) : Encoding (.long (taggedWord n)) n :=
  ⟨MemRep.nat.holds Memory.empty, MemRep.nat.functional Memory.empty, small, rfl⟩

/-- Unboxed tags use the integer returned in the Clight register. -/
def Encoding.byte (b : Bool) : Encoding (.int b.toUInt8.toUInt32) b.toUInt8.toNat :=
  ⟨byteRep, byteRep_unique, _, rfl, by cases b <;> rfl⟩

/-- A result in any universe is uniquely determined by the representation
of the returned index. Other constructors may carry arbitrary fields. -/
def Identifies {i : Closing.Input} {B : Sort u} (rep : Nat → Value → Prop) (index : B → Nat)
    (result : B) (rt : Interface) (xs : List Value) : Prop :=
  let inputs := clightCallInputs i.program rt fun _ : Unit => xs
  let machine := clightSystem i.program rt i.function
  Terminates machine inputs ∧
    ∀ x, inputs.Rep () x → ∀ y, machine.Run x y → ∀ b, rep (index b) y ↔ b = result

/-- A proof of uniqueness at the returned index suffices even for types
whose other values require heap objects. -/
theorem identify {i : Closing.Input} {v : Value} (run : ReturnsValue i v)
    {n : Nat} (encoding : Encoding v n) {B : Sort u} (index : B → Nat) (result : B)
    (agree : index result = n) (unique : ∀ b, index b = n → b = result)
    (rt : Interface) (xs : List Value) (length : i.function.parameters.length = xs.length) :
    Identifies (i := i) encoding.rep index result rt xs := by
  have checked := run.total encoding.rep encoding.functional n encoding.observed rt xs length
  refine ⟨checked.2, ?_⟩
  intro x hx y hy b
  have out := checked.1 () x hx y hy
  constructor
  · exact fun h => unique b (encoding.functional _ _ y h out)
  · rintro rfl
    rw [agree]
    exact out

/-- For a universe-polymorphic result, lift equality through an injective
observation without restricting the result type to the lowest universe. -/
theorem identifyIndex {i : Closing.Input} {n : Nat} (run : ReturnsValue i (.long (taggedWord n)))
    (small : n < 2 ^ 63) {B : Sort u} (index : B → Nat) (inj : Function.Injective index)
    (result : B) (agree : index result = n)
    (rt : Interface) (xs : List Value) (length : i.function.parameters.length = xs.length) :
    Identifies (i := i) (MemRep.nat.holds Memory.empty) index result rt xs :=
  identify run (.boxed n small) index result agree
    (fun _ h => inj (h.trans agree.symm)) rt xs length

/-- An erased quotient stores a representative. A value of the quotient
matches the returned word precisely when some representative does. This
needs no choice of a canonical representative for the other classes. -/
theorem identifyImage {i : Closing.Input} {B : Sort u} {Y : Sort w} {rep : Nat → Value → Prop}
    {index : B → Nat} {value : B}
    (run : ∀ rt xs, i.function.parameters.length = List.length xs →
      Identifies (i := i) rep index value rt xs)
    (pack : B → Y) (result : Y) (agree : pack value = result)
    (rt : Interface) (xs : List Value) (length : i.function.parameters.length = xs.length) :
    let inputs := clightCallInputs i.program rt fun _ : Unit => xs
    let machine := clightSystem i.program rt i.function
    Terminates machine inputs ∧
      ∀ x, inputs.Rep () x → ∀ y, machine.Run x y → ∀ z,
        (∃ b, pack b = z ∧ rep (index b) y) ↔ z = result := by
  obtain ⟨halts, exactResult⟩ := run rt xs length
  refine ⟨halts, ?_⟩
  intro x hx y hy z
  constructor
  · rintro ⟨b, rfl, h⟩
    rw [(exactResult x hx y hy b).mp h, agree]
  · rintro rfl
    exact ⟨value, agree, (exactResult x hx y hy value).mpr rfl⟩

end CertiLean.EmitC.DirectCall
