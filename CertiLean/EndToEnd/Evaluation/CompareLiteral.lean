/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareBranch
public import CertiLean.Simulation.Concrete.UnsignedToNat

/-!
# Literal operands of numerical comparisons

A call to the header converts a 32-bit unsigned literal to a tagged
object. It preserves the other operand, including any heap allocation
read by the subsequent comparison.
-/

@[expose] public section

namespace CertiLean.EmitC.CompareBranch

open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract

local notation "uint" => RuntimeHeaderClight.uint32Type
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The generated call, its local and its 32-bit argument. -/
structure Literal where
  tmp : Clight.Ident
  dst : Clight.Ident
  value : UInt32

/-- The small-literal helper and its internal callees. -/
def Literal.helpers : List Clight.Ident :=
  [cName "lean_unsigned_to_nat", cName "lean_usize_to_nat", cName "lean_box"]

/-- The tagged literal occupies an object slot, just like the other operand. -/
def Literal.setup (l : Literal) (next : Clight.Statement) : Clight.Statement :=
  let fn := Clight.Expr.variable (cName "lean_unsigned_to_nat")
    (.function [uint] object Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some l.tmp) fn [.constInt l.value uint]
  let dst := Clight.Expr.variable l.dst object
  .sequence (.sequence (.sequence .skip call) (.assign dst (.tempVariable l.tmp object))) next

/-- All 32-bit unsigned literals fit the LP64 tag. -/
theorem Literal.stable (l : Literal) (m : Memory.State) {c : NatComparison}
    (domain : c.domain = .nat) :
    BinaryTest.Stable c m (.long (taggedWord l.value.toNat)) l.value.toNat := by
  intro t _
  have small : l.value.toNat < Source.Model.bound := by
    have bound := l.value.toNat_lt
    change l.value.toNat < 2 ^ 63
    omega
  rw [domain]
  simp only [NumberDomain.read, MpzGhost.natOf_taggedWord _ _ small, Option.map_some]

/-- Construct the second operand in a fresh local, keeping the first
available for this comparison and for later branches. -/
theorem Literal.prepare {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {x : Clight.Ident}
    {u : Value} {rest : Clight.Statement}
    (l : Literal) (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (first : Reads i.program rt locals current x u) (distinct : x ≠ l.dst)
    (dst : (l.dst, object) ∈ fn.parameters ++ fn.variables)
    (absent : cName "lean_unsigned_to_nat" ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (latest : TempEnvironment (clightModel i.program rt)) :
    ∃ stored ts, Memory.ActiveLocals i.program rt locals m stored ∧
      Reads i.program rt locals stored x u ∧
      Reads i.program rt locals stored l.dst (.long (taggedWord l.value.toNat)) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (l.setup rest) .stop locals latest current) tr
        (.executing fn rest .stop locals ts stored) := by
  obtain ⟨h⟩ := i.headerCertificates.2
  have callee : cName "lean_unsigned_to_nat" = h.inline.literalIds.unsignedToNat :=
    Option.some.inj h.inline.literalIdentifiers.unsignedToNatIdentifier_eq
  have defined := i.programCertificate.keepsHeader _ h.inline.unsignedToNatMember
  rw [← callee] at defined
  let p := i.program
  have target := (Laws.globalEnvironment p rt current).resolveFunctionMember
    i.programCertificate.definitionNamesNodup defined locals (entry.localAbsent absent)
  obtain ⟨exit, ext, resume⟩ := Clight1Literal.literalUnsignedToNat_computes
    i.programCertificate i.program rfl h rt l.value current
  let value := Value.long (taggedWord l.value.toNat)
  obtain ⟨d, found⟩ := entry.localLookup dst
  obtain ⟨stored, assign, last⟩ := (frame.afterCall ext).store entry found (.pointer _ _) value
  have cast : CastedValue (clightModel p rt) object value := fun _ => rfl
  have read := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  have left : Reads p rt locals stored x u := by
    obtain ⟨b, loc, load⟩ := first
    refine ⟨b, loc, Memory.assign_preserves_other_dereference ?_ assign ?_⟩
    · exact fun same => distinct (Memory.functionEntry_localBlocksInjective p rt entry loc found same.symm)
    · unfold Memory.dereference
      rw [← ext.dereferenceLocation (frame.allocated.blockValid loc)]
      exact load
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign (.variable l.dst object) (.tempVariable l.tmp object)) (.sequence rest .stop)
  obtain ⟨_, steps⟩ := resume (.call (some l.tmp) fn locals latest k)
  have abi := Clight1.LiteralHeader.unsignedToNatFunction_type LP64ClightContext.context h.literalIds
  refine ⟨stored, latest.set l.tmp value, last, left, ⟨d, found, read⟩, _,
    .cons .sequence <| .cons .sequence <| .cons .sequence <|
    .cons .skipSequence <|
    .cons (.call (argumentTypes := [uint]) (resultType := object)
      (convention := Clight.defaultCallingConvention) rfl (target.evaluation latest)
      (.cons .constInt rfl .nil) target.findFunction abi) <| steps.trans <|
    .cons .returnState <| .cons .skipSequence <|
    .cons (.assign (.local found) Tactic.ClightSteps.EvalExpr.temp_set_self rfl assign) <|
    .cons .skipSequence (.refl _)⟩

/-- Execute the next branch in the frame produced by the literal call. -/
theorem Literal.execute {i : Closing.Input} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {m initial current : Memory.State} {xs : List Value} {x : Clight.Ident}
    {u : Value} {o : UInt8} {rest : Clight.Statement}
    (l : Literal) (entry : Laws.Clight1FunctionEntry i.program rt fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m current)
    (first : Reads i.program rt locals current x u) (distinct : x ≠ l.dst)
    (dst : (l.dst, object) ∈ fn.parameters ++ fn.variables)
    (absent : cName "lean_unsigned_to_nat" ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (latest : TempEnvironment (clightModel i.program rt))
    (next : ∀ stored ts, Memory.ActiveLocals i.program rt locals m stored →
      Reads i.program rt locals stored x u →
      Reads i.program rt locals stored l.dst (.long (taggedWord l.value.toNat)) →
      Returns i.program rt fn locals m rest ts stored o) :
    Returns i.program rt fn locals m (l.setup rest) latest current o := by
  obtain ⟨stored, ts, last, left, right, _, setup⟩ :=
    l.prepare (rest := rest) entry frame first distinct dst absent latest
  obtain ⟨final, kept, tr, run⟩ := next stored ts last left right
  exact ⟨final, kept, _, setup.trans run⟩

end CertiLean.EmitC.CompareBranch
