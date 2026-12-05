(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The one import of the Lean model that the lemmas of this directory are
   stated over (README.md, "One import universe").  run.sh writes
   out/step.ndjson, the closure of these roots exported from the Lean
   environment by lean4export:
   - the Cop classification functions of LeanCodegen.CompCert.V318.Concrete
     (removeAttributes, typeConversion, classifyBool, classifyCast,
     classifyNegative, classifyNotInt, classifyBinaryArithmetic,
     binaryArithmeticType, classifyAdd, classifySubtract, classifyShift,
     classifyCompare, classifyFunction, classifySwitch);
   - the Clight syntax types Expr, Statement, Fundef and ProgramInput
     (LeanCodegen.CompCert.V318.Clight) and ProgramInput.OffsetsInRange;
   - the values (Concrete.Value), the memory operations State.load,
     State.store, State.allocate, State.free, State.malloc,
     State.validPointer, State.loadBytes and State.storeBytes and the empty
     state Memory.empty (Concrete.Memory.Basic);
   - Lean's Nat.mod_add_div, Nat.mod_lt and Nat.div_add_mod (used by
     Memory.v), String.ofList and Char.ofNat;
   - the Clight step relation ClightSemantics.Step and Steps (over an
     arbitrary Model), with EvalExpr and EvalLValue, and the concrete model
     Concrete.clightModel;
   - the literals BridgeEmitted.toneOfInput and BridgeEmitted.keepOptInput
     of lean/Emitted.lean, the Clight program inputs of the toneOf and
     keepOpt certificates (Emitted.v, KeepOpt.v), and the contract of
     lean_inc there: BridgeEmitted.incExternal, IncCall and IncIncludes
     (KeepOpt.v);
   - Lean's initial state ClightSemantics.InitialState (Initial.v), and for
     the identifications at toneOf (Initial.v; README.md, "G1 and G2") the
     literal BridgeEmitted.toneOfFunction of lean/Emitted.lean,
     Concrete.Laws.Clight1FunctionEntry, UInt8.toUInt32 and
     EndToEnd.ToneOf.toneWord.
   Every declaration of the closure is re-checked by Rocq's kernel through
   rocq-lean-import, in Error Mode "Fail": every entry must be accepted, so
   the syntax, value and memory types that Types.v .. Offsets.v relate to
   CompCert's are the very constants that Step and clightModel use.
   The import is split at four entries that have checked replacements
   (patches/0009): Char.ofNatAux, Nat.Internal.Linear.ExprCnstr.denote_toNormPoly,
   Nat.mul_add_div._f and LeanCodegen.RuntimeLimits.lean64._proof_1 (lines
   @CHAR_LINE@, @NORM_LINE@, @MAD_LINE@ and @LIMITS_LINE@ of the export, filled
   in by run.sh); CharOfNatAux.v, DenoteToNormPoly.v, MulAddDiv.v and
   RuntimeLimitsLean64.v define and register the replacements.  Each entry after
   Char.ofNatAux has a 30 s bound, except
   Scalar.comparisonOfOperation._sparseCasesOn_1 (lines @SPARSE_LINE@ to
   @SPARSE_END@), which takes about 30 s and gets a 120 s bound; an entry
   that exceeds its bound fails the import. *)
From LeanImport Require Import Lean.
Set Lean Error Mode "Fail".
Lean Import "out/step.ndjson" 1 @CHAR_LINE@.
Load "CharOfNatAux.v".
Set Lean Line Timeout 30.
Lean Import "out/step.ndjson" @CHAR_LINE@ @NORM_LINE@.
Load "DenoteToNormPoly.v".
Lean Import "out/step.ndjson" @NORM_LINE@ @MAD_LINE@.
Load "MulAddDiv.v".
Lean Import "out/step.ndjson" @MAD_LINE@ @SPARSE_LINE@.
Set Lean Line Timeout 120.
Lean Import "out/step.ndjson" @SPARSE_LINE@ @SPARSE_END@.
Set Lean Line Timeout 30.
Lean Import "out/step.ndjson" @SPARSE_END@ @LIMITS_LINE@.
Load "RuntimeLimitsLean64.v".
(* ../compose/run.sh splits this last import again at every checked replacement of
   ../roots/lists.sh whose constant the export declares after @LIMITS_LINE@
   (../compose/import_tail.sh: UInt64.ofNatLT and the other Init
   constants of a batch's UInt64 and USize rows). *)
Lean Import "out/step.ndjson" @LIMITS_LINE@.
Print Assumptions Char_ofNatAux_checked.
Print Assumptions denote_toNormPoly_checked.
Print Assumptions mul_add_div_f_checked.
Print Assumptions lean64_proof_1_checked.
Print Assumptions LeanCodegen_CompCert_V318_ClightSemantics_Step.
