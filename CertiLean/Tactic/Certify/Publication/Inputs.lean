/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Names
public import CertiLean.Tactic.Certify.Call.Route
public import CertiLean.Tactic.Certify.Module

/-! # Sharing kernel checks across initializer certificates

The concrete reads and push certificates use the readiness proofs. The final getter
depends on the builder proofs. Bundle each group once, then expose the original
declarations through projections. The kernel validates every component.
-/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab
open CertiLean.EndToEnd

/-- A theorem to check together with other proofs over the same emitted program. -/
structure PublicationFact where
  name : Name
  type : Expr
  value : Expr
  doc : String

/-- Resolve references to earlier proofs in this batch. -/
private def proofTerms (facts : Array PublicationFact) : NameMap Expr := Id.run do
  let mut terms : NameMap Expr := {}
  for fact in facts do
    let value := fact.value.replace fun e => if e.isConst then terms.find? e.constName else none
    terms := terms.insert fact.name value
  return terms

/-- Build the conjunction with the original theorem types in order. -/
private def factPair (facts : Array PublicationFact) (terms : NameMap Expr) : Expr × Expr := Id.run do
  let mut type := mkConst ``True
  let mut proof := mkConst ``True.intro
  for fact in facts.reverse do
    proof := mkApp4 (mkConst ``And.intro) fact.type type (terms.get! fact.name) proof
    type := mkApp2 (mkConst ``And) fact.type type
  return (type, proof)

/-- Export the named conjunction and each named proof. -/
private def exportFacts (name : Name) (facts : Array PublicationFact) (type proof : Expr) (doc : String) :
    TermElabM Unit := do
  let _ ← addTheorem name type proof doc
  let mut rest := mkConst name
  for fact in facts do
    let _ ← addTheorem fact.name fact.type (mkProj ``And 0 rest) fact.doc
    rest := mkProj ``And 1 rest

/-- Package type-and-term pairs in a product of heterogeneous certificates. -/
private def dataPair (items : Array (Expr × Expr)) : Expr × Expr := Id.run do
  let mut type := mkConst ``Unit
  let mut term := mkConst ``Unit.unit
  for (ty, value) in items.reverse do
    term := mkApp4 (mkConst ``Prod.mk [0, 0]) ty type value term
    type := mkApp2 (mkConst ``Prod [0, 0]) ty type
  return (type, term)

/-- Define the product once and return its fields in input order. -/
private def exportData (name : Name) (items : Array (Expr × Expr)) (type term : Expr) (doc : String) :
    TermElabM (Array Expr) := do
  addDefinition name type term doc
  let mut rest := mkConst name
  let mut fields := #[]
  for _ in items do
    fields := fields.push (mkProj ``Prod 0 rest)
    rest := mkProj ``Prod 1 rest
  return fields

/-- Share reduction of the generated program across a batch of data certificates.
Return projections in the supplied order. Their types can be reused by later
claims without rechecking the embedded proof fields. -/
def publicationData (name : Name) (items : Array (Expr × Expr)) (doc : String) :
    TermElabM (Array Expr) := do
  if items.isEmpty then return #[]
  let (type, term) := dataPair items
  exportData name items type term doc

/-- Check all stage inputs in a single definition. Lifting the conjunction
to Type allows the two collections of data to share its kernel reductions. -/
def checkStageInputs (ns : Name) (ready : Array PublicationFact)
    (reads pushes : Array (Expr × Expr)) : TermElabM (Array Expr × Array Expr) := do
  let (ty, proof) := factPair ready (proofTerms ready)
  let lines := (mkApp (mkConst ``PLift [.zero]) ty, mkApp2 (mkConst ``PLift.up [.zero]) ty proof)
  let objects := dataPair reads
  let arrays := dataPair pushes
  let #[lineProof, objectData, arrayData] ← publicationData (ns ++ `stageInputs)
    #[lines, objects, arrays] "The readiness, constructor reads and array pushes of this chain."
    | throwError "expected three stage input groups"
  exportFacts (ns ++ `lineReadiness) ready ty (mkProj ``PLift 0 lineProof)
    "The initializer bodies pass their line checks."
  let objects ← exportData (ns ++ `builderReads) reads objects.1 objectData
    "The concrete once reads of constructor results."
  let arrays ← exportData (ns ++ `pushCertificates) pushes arrays.1 arrayData
    "The checked array initializers in this chain."
  return (objects, arrays)

/-- Validate the getter and its builders together. Preserve the separate
conjunction of builder facts and the exact statement of the getter. -/
def checkPublicationResult (ns : Name) (builders : Array PublicationFact)
    (result : PublicationFact) : TermElabM Unit := do
  let terms := proofTerms builders
  let (ty, proof) := factPair builders terms
  let value := result.value.replace fun e => if e.isConst then terms.find? e.constName else none
  let name := ns ++ `publication
  let _ ← addTheorem name (mkApp2 (mkConst ``And) ty result.type)
    (mkApp4 (mkConst ``And.intro) ty result.type proof value)
    "The checked builders and their complete publication sequence."
  exportFacts (ns ++ `builderCertificates) builders ty (mkProj ``And 0 (mkConst name))
    "Checked constructor bodies, refinements and publications."
  let _ ← addTheorem result.name result.type (mkProj ``And 1 (mkConst name)) result.doc

/-- Use the same aliases as the initializer route so existing module certificates
can refer to these checked definitions directly. -/
private def addInput (ns : Name) (index : Nat) (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (inline : Bool) : TermElabM Expr := do
  let some defn := evaluation.definitions[index]? | throwError "missing initializer {index}"
  let input := mkConst (ns ++ `input)
  addDefinition input.constName (mkConst ``Closing.Input)
    (← callsInputOf recordE evaluationE validE checksE index inline)
    s!"The checked input of the initializer `{defn.declaration.name}`."
  for (name, accessor) in [(`program, ``Closing.Input.program), (`code, ``Closing.Input.code),
      (`function, ``Closing.Input.function), (`declaration, ``Closing.Input.declaration)] do
    let e := mkApp (mkConst accessor) input
    addDefinition (ns ++ name) (← inferType e) e
      s!"The {name} of the initializer `{defn.declaration.name}`."
  return input

/-- Add the input aliases and assemble the readiness proofs for a later batch. -/
def preparePublicationInputs (evaluation : Evaluation)
    (recordE evaluationE validE checksE : Expr) (jobs : Array (Name × Nat))
    (inline : Bool := false) : TermElabM (Array PublicationFact) := do
  let some (first, _) := jobs[0]? | return #[]
  let reference := mkConst (first ++ `input)
  let same ← mkEqRefl recordE
  let (bits, eq) ← Quote.unquoteSourceIdentifiers (← getConstInfo evaluationE.constName).value!
  let mut facts : Array PublicationFact := #[]
  for (ns, index) in jobs do
    let input ← addInput ns index evaluation recordE evaluationE validE checksE inline
    let type := mkApp (mkConst ``Closing.Input.LineCalleeReady) input
    let proof := mkAppN (mkConst ``Closing.Input.of_indexedLineChecks)
      #[input, reference, same, bits, eq, ← mkEqRefl (mkConst ``Bool.true)]
    facts := facts.push ⟨ns ++ `ready, type, proof, "The input is ready for line validation."⟩
  return facts

end CertiLean.Tactic.Certify.Once
