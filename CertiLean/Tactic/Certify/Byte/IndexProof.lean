/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Certify.CodeName

public import CertiLean.EndToEnd.Certify.CodeName
public import CertiLean.EndToEnd.Evaluation.ByteIndexRefinement
public import CertiLean.Tactic.Certify.CheckedDecl

/-!
# The theorems of the byte-enumeration index route

The constants that the byte-index route adds under the namespace `ns` for the root `root` of the
recording `recordName`, the implementation that Lean selects for the constructor index `spec` of a
closed fieldless enumeration passed as a byte (`byteEnumeration?`, `ctorIdxImplementation?`):

* `addByteIndexRefines` evaluates the recording at `Config.lp64OriginalImmediate` with its imported
  initializers and adds the prepared recording `ns.byteIndex` (`ByteIndex.Prepared.ofChecks`), the
  kernel-checked `ns.checks` of its row, the source body `ns.byteIndexBody`, the framed runs
  `ns.byteIndexRuns`, `ns.program`, `ns.function` and `ns.refines`: the lowered function refines
  the recorded LCNF at every target runtime when the source primitives satisfy the three byte laws
  (`Source.Model.ByteTagSound`, `ByteIndex.Prepared.refines_of_byteTagSound`);
* `addByteIndexReturns` first checks that `root` is the implementation of `spec` and that the domain
  of `spec` is such an enumeration (it throws an error otherwise, before adding anything), then adds
  the same constants and `ns.byteIndexEncoding` (the byte
  of each value, `Bool.toUInt8` for `Bool` and its `ctorIdx` as a `UInt8` otherwise, has the number
  `spec value`) and `ns.returnsValue`: at every runtime, `ns.function` returns the tagged word of
  `spec value` on that byte (`Returns`, by `ByteIndex.Prepared.entryReturns`).
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Elab CertiLean.EndToEnd CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- Check the source and lowering of the implementation row. No term in these certificates
uses the safe enumeration or its constructor names as constants. -/
private def addByteIndexRecord (root recordName ns : Name) : TermElabM KernelCost := do
  let addDef (suffix : Name) := addElabDefinition (ns ++ suffix)
  let ident (suffix : Name) := mkCIdent (ns ++ suffix)
  let recExpr := mkConst recordName
  let initCost ← addValue (ns ++ `initializers) (ns ++ `initializers_eq)
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))
    (← mkAppM ``Recording.importedInitializers? #[recExpr]) none true
  let cfg ← mkAppM ``Config.lp64OriginalImmediate #[mkConst (ns ++ `initializers)]
  let evalCost ← addValue (ns ++ `evaluation) (ns ++ `evaluation_eq) (mkConst ``Evaluation)
    (← mkAppM ``evaluate #[cfg, recExpr]) none false
  let rootTerm ← exprToSyntax (toExpr root)
  let prepared := ident `byteIndex
  let checks := ident `checks
  addDef `byteIndex (← `(ByteIndex.Prepared.ofChecks $rootTerm $(ident `initializers_eq)
    $(ident `evaluation_eq) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    "The assembled recording and its unique row for the requested implementation."
  let checked ← addElabTheorem (ns ++ `checks) (← `(($prepared).candidate.Checked))
    (← `(by constructor <;> kernel_rfl)) "The complete lowered caller and the internal wrapper."
  let body := ident `byteIndexBody
  addDef `byteIndexBody (← `(show ByteIndex.SourceBody ($prepared).candidate.row.declaration from
    ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩)) "The checked impure source body of the selected implementation."
  let runName := ns ++ `byteIndexRuns
  let runProof ← elabClosed runName (← `(($prepared).framedByteRuns $checks $body ($body).value_eq))
  let runs ← addTheorem runName (← inferType runProof) runProof
    "The source result under the three byte-operation laws and the framed call at every target runtime."
  addDef `program (← `(($prepared).entryProgram)) "The checked program assembled from this recording."
  addDef `function (← `(($prepared).entryFunction)) "The lowered implementation of the index."
  return { heartbeats := initCost + evalCost + checked.heartbeats + runs.heartbeats
           milliseconds := checked.milliseconds + runs.milliseconds }

/-- Add `ns.refines`, the refinement of the recorded implementation `ns.byteIndex`: the lowered
index refines its recorded LCNF at every target runtime under the premise that the source
primitives satisfy the three byte laws (`Source.Model.ByteTagSound`: byte boxing, tag lookup and
release; `ByteIndex.Prepared.refines_of_byteTagSound`). -/
private def addByteIndexRefinesClaim (ns : Name) : TermElabM KernelCost := do
  let name := ns ++ `refines
  let prepared := mkCIdent (ns ++ `byteIndex)
  let body := mkCIdent (ns ++ `byteIndexBody)
  let proof ← elabClosed name (← `(($prepared).refines_of_byteTagSound $(mkCIdent (ns ++ `checks))
    $body ($body).value_eq))
  addTheorem name (← inferType proof) proof
    "The lowered index refines its recorded LCNF under the byte box, tag and release laws."

/-- A refinement of the actual impure implementation, even if the safe enumeration cannot
be copied. The three source operations are restricted; the target runtime is arbitrary. -/
def addByteIndexRefines (root recordName ns : Name) : TermElabM KernelCost := do
  let record ← addByteIndexRecord root recordName ns
  let checked ← addByteIndexRefinesClaim ns
  return { heartbeats := record.heartbeats + checked.heartbeats
           milliseconds := record.milliseconds + checked.milliseconds }

/-- Prove a byte-enumeration index directly from the root-selected compiler recording.
The safe return and the framed source/target runs use the same implementation row; the
refinement `ns.refines` under the byte laws (`addByteIndexRefinesClaim`) is proved for that
row too. -/
def addByteIndexReturns (spec root recordName ns : Name) : TermElabM KernelCost := do
  let env ← getEnv
  let domain := spec.getPrefix
  unless ctorIdxImplementation? env spec == some root && (byteEnumeration? env domain).isSome do
    throwError "not the generated constructor index of a byte enumeration: {spec}"
  let record ← addByteIndexRecord root recordName ns
  let refined ← addByteIndexRefinesClaim ns
  let ident (suffix : Name) := mkCIdent (ns ++ suffix)
  let prepared := ident `byteIndex
  let checks := ident `checks
  let encode ← withLocalDeclD `value (mkConst domain) fun value => do
    let byte := if domain == ``Bool then mkApp (mkConst ``Bool.toUInt8) value else enumByte domain value
    exprToSyntax (← mkLambdaFVars #[value] byte)
  let specId := mkCIdent spec
  let encoded ← addElabTheorem (ns ++ `byteIndexEncoding) (← `(∀ value : $(mkCIdent domain),
    ($encode value).toNat = $specId value)) (← `(by intro value; cases value <;> rfl))
    "The byte passed to the C function represents the safe constructor index."
  let returned ← addElabTheorem (ns ++ `returnsValue) (← `(∀ value : $(mkCIdent domain),
    Returns $(ident `program) $(ident `function) [.uint8 ($encode value)]
      (.uint64 (Concrete.Runtime.taggedWord ($specId value)))))
    (← `(($prepared).entryReturns $checks (encode := $encode)
      (index := $specId) $(ident `byteIndexEncoding)))
    "At every runtime, the internal caller returns the tagged index of each source constructor."
  return {
    heartbeats := record.heartbeats + refined.heartbeats + encoded.heartbeats + returned.heartbeats
    milliseconds := record.milliseconds + refined.milliseconds + encoded.milliseconds +
      returned.milliseconds }

end CertiLean.Tactic.Certify
