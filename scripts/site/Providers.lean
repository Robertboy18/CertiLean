/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import Lean
import Lake
import Lake.Load.Lean.Elab
import CertiLean.Tactic.Decide.Linker

/-!
# Which external declarations have a Lean implementation?

Use the same export table, type comparison, borrow checks and runtime
forwarders as the certificate linker. An export identifies a separate
function whose proof can be inspected. It supplies no theorem about the
external declaration or the linked binary.
-/

open Lean CertiLean.Tactic.Decide

/-- Record matching exports and explain any rejected match. -/
private def providers (env : Environment) : Json := Id.run do
  let owner (f : Name) := (env.getModuleIdxFor? f).map fun i => env.header.moduleNames[i.toNat]!
  let exports := exportedFunctions #[env]
  let mut rows := #[]
  for (f, _) in env.constants do
    let some symbol := getExternNameFor env `c f | continue
    let some mod := owner f | continue
    let fields := [("module", toJson mod.toString), ("name", toJson f.toString),
      ("symbol", toJson symbol)]
    match implementation? #[env] exports f with
    | .ok none => continue
    | .error why => rows := rows.push (Json.mkObj (("rejected", toJson why) :: fields))
    | .ok (some body) =>
      let some m := owner body.function | continue
      rows := rows.push <| Json.mkObj <| fields ++
        [("provider", toJson body.function.toString), ("providerModule", toJson m.toString),
         ("forwarded", toJson body.forward?.isSome)]
  return .arr rows

run_cmd IO.println (providers (← getEnv)).compress
