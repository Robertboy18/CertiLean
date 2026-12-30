/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanTest.Certify.OnlyVoid
import CertiLean.Tactic.Certify.Info

/-! # An ordinary function declared with no C parameters -/

namespace CertiLeanTest.OnlyVoid

open Lean CertiLean CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

/-- This definition is present in the translation unit. -/
@[noinline] def localRead : BaseIO UInt64 := pure 20

/-- Both functions consume only the IO token. One has a declaration in
the caller's translation unit, the other also has a definition. -/
def useRead : BaseIO UInt64 := do
  let n ← read
  let m ← localRead
  pure (n + m)

set_option certified.openCalls true in
certilean useRead

open useRead.certified

/-- This is an ordinary call of a separately compiled declaration. -/
theorem external :
    imports.items.map (fun item => (item.name, item.dropped, item.arguments, item.unprototyped)) =
      [(``read, [true], [], true)] := rfl

open CertiLean.EmitC

private def designators (context : Direct.Context) (n : Name) :
    Except Direct.Error (Bool × Surface.Expr × Surface.Expr) := do
  let info ← Direct.requireFunction context n
  return (info.declarationIsExternal, ← Direct.functionGlobal info, ← Direct.closureGlobal info)

/-- The declaration `uint64_t read();` has no prototype. A closure entry
still requires an exact prototype. -/
theorem imported :
    let symbol := (imports.get ⟨0, by decide +kernel⟩).symbol
    designators input.directContext ``read = .ok (true,
      .global symbol (.unprototypedFunction .uint64),
      .global symbol (.function .uint64 [])) := by
  dsimp only
  kernel_rfl

/-- A local definition supersedes its declaration during lowering. -/
theorem localDefinition :
    let symbol := input.resolved.environment.symbolStem ``localRead
    designators input.directContext ``localRead = .ok (false,
      .global symbol (.function .uint64 []),
      .global symbol (.function .uint64 [])) := by
  dsimp only
  kernel_rfl

#assert_axioms useRead.certified.refines external imported localDefinition

end CertiLeanTest.OnlyVoid
