/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushEndpoint
public import CertiLean.Tactic.Certify.Report.Claim.Table

/-!
# Scalar array calls on initialized heaps

A warm writer asks for the layout of existing arrays. The checked form
proves a successful replay with the binary64 capacity test and constructs
a representation of the resulting graph with that layout.
-/

public meta section

namespace CertiLeanCertify.ScalarWriter

open Lean CertiLean CertiLean.EndToEnd CertiLean.Tactic.Certify
open CertiLean.CompCert.V318.Concrete.Runtime

/-- This concerns existing buffers only. Caller buffers are constructed. -/
def storage : String :=
  "ScalarPush.Storage on the initialized heap (the array headers record width and capacity, \
   and nonpersistent buffers have write and release permissions)"

/-- The contract list is fixed by this reader, with no ordinary functions
or substitutions left abstract. The eighth switch enables binary64 data. -/
def form? (env : Environment) (type : Expr) :
    Option (Array String × String × ClaimMemories) := do
  let type := type.consumeMData
  let held := ClaimMemories.reached (.graph "HeapGraph.Extended" #[routeTiePremise])
  let reader := "For each finite caller graph extending the heap, the proof constructs \
    target memory. Each binary64 push uses the lean_float_array_push contract on its \
    actual buffer, including when a shared or full buffer must be copied."
  if type.isAppOfArity ``ScalarPush.WarmGraphs 3 then
    let input := type.getArg! 0
    guard (type.getArg! 2 == input)
    let (config, warm) ← TableScope.details? env input (type.getArg! 1) 8
    guard ((config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.false)
    let bytes := if config.appArg!.isConstOf ``Bool.true then
        #["ByteStorage at the warm starting heap"]
      else #[]
    return (warm ++ #["HeapHeld at the warm starting heap", storage] ++ bytes, reader, held)
  let post := type.getForallBody
  guard (post.isAppOfArity ``CheckedStartup 15 && post.appArg!.isAppOfArity ``ScalarPush.afterGraphs 3)
  let test := mkApp (mkConst ``ScalarPush.capacities) (mkNatLit 8)
  guard (post.getArg! 0 == test)
  let (config, _, start) ← TableScope.initialized? env type ``ScalarPush.afterGraphs
    (some (mkConst ``Contract.floatArrayPushEntry)) 8 (mkApp (mkConst ``CheckedStartup) test)
  guard ((config.getArg! 0 |>.getArg! 1).isConstOf ``Bool.false)
  return (#[], start.scope ++ ". The assignments and once initializers run in dependency \
    order. The proof checks every binary64 buffer capacity in the resulting source heap \
    and constructs the reader memory while preserving the global slots. " ++ reader, held)

end CertiLeanCertify.ScalarWriter
