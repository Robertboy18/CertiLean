/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ArithmeticComparison
public import CertiLean.EndToEnd.Evaluation.ArithmeticPair

/-!
# Introducing a small literal before a pair of arithmetic calls

An unsigned literal is a tagged natural on LP64. Its assignment supplies
one local operand and leaves the other operands in their original slots.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber (Stored)

local notation "uint" => RuntimeHeaderClight.uint32Type
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The literal destination and the unshadowed runtime name. -/
structure LiteralSite (fn : Clight.Function) (lit : Literal) : Prop where
  dst : (lit.dst, object) ∈ fn.parameters ++ fn.variables
  absent : cName "lean_unsigned_to_nat" ∉ (fn.parameters ++ fn.variables).map Prod.fst

variable {i : Closing.Input} {d : DigitTable} {lit : Literal}
  {locals : LocalEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
  {temps : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))}
  {fn : Clight.Function} {m initial current : Memory.State} {xs : List Value}

/-- Use the actual unsigned-to-natural helper. All its arguments fit in
one tag, independently of the digit table. -/
theorem LiteralSite.run (site : LiteralSite fn lit)
    (entry : Laws.Clight1FunctionEntry i.program (chosenBase i.program d.ghost)
      fn xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program (chosenBase i.program d.ghost) locals m current)
    (latest : TempEnvironment (clightModel i.program (chosenBase i.program d.ghost))) :
    let rt := chosenBase i.program d.ghost
    ∃ stored w, Stored i.program d locals m initial current stored lit.dst w
        Numbers.nat lit.value.toNat ∧
      ∀ tail, ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing fn (lit.setup tail) .stop locals latest current) tr
        (.executing fn tail .stop locals (latest.set lit.tmp w) stored) := by
  let p := i.program
  let rt := chosenBase p d.ghost
  obtain ⟨h⟩ := i.headerCertificates.2
  have callee : cName "lean_unsigned_to_nat" = h.inline.literalIds.unsignedToNat :=
    Option.some.inj h.inline.literalIdentifiers.unsignedToNatIdentifier_eq
  have defined := i.programCertificate.keepsHeader _ h.inline.unsignedToNatMember
  rw [← callee] at defined
  let test : Test := ⟨cName "lean_unsigned_to_nat", lit.tmp, lit.dst⟩
  have ready : OwnedNumber.Site p fn test _ := ⟨defined, site.absent, site.dst⟩
  have abi := Clight1.LiteralHeader.unsignedToNatFunction_type LP64ClightContext.context h.literalIds
  apply OwnedNumber.step (t := test) (types := [uint]) (args := [.constInt lit.value uint])
    (vs := [.int lit.value]) _ abi i.programCertificate.definitionNamesNodup ready
    entry frame latest (.cons .constInt rfl .nil)
  have small : lit.value.toNat < Source.Model.bound := by
    have bound := lit.value.toNat_lt
    change lit.value.toNat < 2 ^ 63
    omega
  obtain ⟨exit, ext, resume⟩ := Clight1Literal.literalUnsignedToNat_computes
    i.programCertificate i.program rfl h rt lit.value current
  refine ⟨exit, _, ext, .tagged (MpzGhost.taggedWord_odd small),
    MpzGhost.natOf_taggedWord d.ghost exit small, ?_⟩
  intro caller tmp locs ts k
  obtain ⟨_, steps⟩ := resume (.call (some tmp) caller locs ts k)
  exact ⟨_, steps.trans (.single .returnState)⟩

end CertiLean.EmitC.ArithmeticChain
