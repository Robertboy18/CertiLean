/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.FloatText.Endpoint
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# The runtime of a claim with floating-point formatting

The formatter answers occur in both the selected contracts and the
source step. Check the complete statement before reporting that they
are arbitrary. The formatters are additional parameters of a caller,
independent of the ordinary foreign answers.
-/

public meta section

namespace CertiLeanCertify.FormatterScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- The root's declaration, code, function and program all come from
the same input. Both answer variables must occur in the right places. -/
def Claim (input : Closing.Input) (file : CheckedTable.File input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (formatters : FloatText.Answers)
    (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ FloatText.entries formatters (CheckedTable.enabled input.program FloatText.symbol)) →
    ∀ value : Name → SourceValue,
      (∀ entry ∈ file.module.cells, GeneratedValueType (value entry.1) entry.2.1) →
    ∀ codes : Name → Value,
      CountedStaticReachedRunsAt codes input.program
        (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((FloatText.source file formatters value gives).closeCallsAt file.globals file.declarations)
        (nonvoidEntries input.declaration.params.toList) (fun _ => file.warm value)
        input.function input.declaration input.code

/-- The same formatting contracts are needed before and after the
proof that prepares the reader's arguments. -/
private def formatterRuntime? (ordinary : Expr) : Option CountedRuntime := do
  let contracts ← Answers.contractNames? ordinary
  return { externs := true, asked := contracts.map (·.replace "`" "") ++
    ["the declared floating-point formatters (lean_float_to_string or lean_float32_to_string), \
      returning fresh counted ASCII strings that fit LP64 for every bit pattern. All NaNs \
      yield NaN. Other answers, including for infinities and signed zeros, may be any fixed \
      function at each precision"] }

/-- Read the ordinary contracts as on the counted route. A fixed
formatter, a missing contract or a different caller gets no match. -/
def runtime? (type : Expr) : Option CountedRuntime := do
  let #[_, _, ordinary] ← (template% Claim).instance? type | none
  formatterRuntime? ordinary

/-- A checked initialization discharges all of the caller's static
and once-slot requirements. The two fixed formatters remain external. -/
def initialized? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let (config, ordinary, start) ← TableScope.initialized? env type ``FloatText.afterGraphs
  guard ((config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.false)
  let runtime ← formatterRuntime? ordinary
  let scope := start.scope ++ ". The initializer proof places the statics and fills the \
    cached values in the initial C memory. For every finite argument graph extending that \
    heap, the proof constructs the caller memory. The reader runs under " ++
    runtime.scope ++ ", with independently quantified foreign answers."
  return (#[], scope, .reached (.graph "HeapGraph.Extended" #[routeTiePremise]))

end CertiLeanCertify.FormatterScope
