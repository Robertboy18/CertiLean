/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.CallSearch
import CertiLean.EmitC.Text.Basic
import Lean.Compiler.LCNF.EmitC
import Lean.Elab.Command

/-! # Bounds of natural literals in generated code -/

namespace CertiLeanTest.NatLiteralBounds

inductive Boundary where
  | beforeU32 | firstU64 | nextU64 | lastTagged | firstHeap | lastU64 | firstDecimal | nextDecimal
  deriving Inhabited

@[noinline] def value : Boundary → Nat
  | .beforeU32 => 4294967295
  | .firstU64 => 4294967296
  | .nextU64 => 4294967297
  | .lastTagged => 9223372036854775807
  | .firstHeap => 9223372036854775808
  | .lastU64 => 18446744073709551615
  | .firstDecimal => 18446744073709551616
  | .nextDecimal => 18446744073709551617

open Lean Lean.Compiler.LCNF CertiLean.EmitC.ConstructorCorrespondence

run_cmd Elab.Command.liftCoreM do
  let output ← emitCForDecls (← getEnv).mainModule (← getLocalImpureDecls)
  for (sample, function, suffix) in #[
      (Boundary.beforeU32, "lean_unsigned_to_nat", "u"),
      (.firstU64, "lean_uint64_to_nat", "ULL"), (.nextU64, "lean_uint64_to_nat", "ULL"),
      (.lastTagged, "lean_uint64_to_nat", "ULL"), (.firstHeap, "lean_uint64_to_nat", "ULL"),
      (.lastU64, "lean_uint64_to_nat", "ULL"),
      (.firstDecimal, "lean_cstr_to_nat", ""), (.nextDecimal, "lean_cstr_to_nat", "")] do
    let digits := toString (value sample)
    let argument := if suffix.isEmpty then "\"" ++ digits ++ "\"" else digits ++ suffix
    let expected := function ++ "(" ++ argument ++ ")"
    unless literalValue (.nat (value sample)) == expected && output.contains expected do
      throwError "the model or the pinned emitter did not produce {expected}"

open CertiLean.EmitC.Surface

private def designator := Expr.global "wrap" (.function .uint64 [])

private def branch : Statement :=
  .switch (.local "tag" .uint64) [(some 0, [.skip]), (none, [.return (some
    (.call (.local "indirect" (.pointer (.function .uint64 [.uint64])))
      [.call (.parenthesized designator) [] .uint64] .uint64))])]

private def prototype : ExternalItem :=
  .functionDeclaration { linkage := .plain, result := .uint64, name := "wrap", parameters := [] }

private def sample (body : List Statement) : TranslationUnit :=
  ⟨[prototype, .conditional "ENABLED" [] [.functionDefinition {
    linkage := .internal, name := "caller", parameters := [], result := .uint64, body }]]⟩

example : (sample [.label "_start" [.codeBlock [branch]]]).callsAny (· == "wrap") = true := by decide +kernel

example : (sample [branch]).callsAny (· == "indirect") = false := by decide +kernel

example : (sample [.expression (.addressOf designator (.pointer (.function .uint64 []))),
    .expression (.string "wrap" .signed), .return (some (.local "wrap" .uint64))]).callsAny (· == "wrap") = false := by
  decide +kernel

end CertiLeanTest.NatLiteralBounds
