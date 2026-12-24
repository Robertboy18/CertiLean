/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Array.Module

/-!
# The array module claim with self tail members, at no self tail member

The claim of the members of a module with count steps, `Array` calls and self tail members
(`EndToEnd.Closing.countedArraySelfTailMembersCallRunAt`) holds for every program, every module and
every list of self tail callees of it. At the empty list its premises on the bodies are those of
the members claim without self tail members (`EndToEnd.Closing.countedArrayMembersCallRunAt`): the
premises on the self tail callees hold with no callee, and every declaration is one of the other
members. The example below states this; it is one instance of the general theorem.
-/

namespace CertiLeanTest.Certify.ArraySelfTail

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify.ArrayCall (GatedArrayCountedTie StringsDefined ThunksDefined
  arrayEntries)

/-- At no self tail member, the claim of the members of a module with distinct names follows from the
premises of `EndToEnd.Closing.countedArrayMembersCallRunAt`. -/
example {input : Closing.Input} {members : List Closing.Input}
    {functions : Name → Option Clight.Function} (facts : Closing.MembersLinked members functions)
    {runtime : MpzGhost → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : ∀ ghost : MpzGhost, ContractLayer.IncludesOf arrayEntries (runtime ghost) ghost)
    (namesNodup : ((members.map Closing.Input.declaration).map (·.name)).Nodup)
    (callees :
      ∀ ghost : MpzGhost, ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (runtime ghost),
          callee.declaration = member.declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          functions member.declaration.name = some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate input.program
            (runtime ghost) projectionIds (members.map Closing.Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Closing.Input.declaration)))
            functions callee true [] callee.code)
    {excluded : List Name} {checked : List (Decl .impure)}
    (lines :
      (members.all fun member => ContractLine.checkCounted excluded checked member.code) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    {member : Closing.Input} (mem : member ∈ members)
    (lookup : functions member.declaration.name = some member.function) :
    ∀ ghost : MpzGhost,
      CountedArrayModuleCallRefinesAt input.program (runtime ghost) projectionIds
        (members.map Closing.Input.declaration) member.function member.declaration member.code :=
  Closing.countedArraySelfTailMembersCallRunAt facts includes namesNodup (fun _ => [])
    (fun _ _ none => nomatch none) (fun _ _ none => nomatch none)
    (fun ghost member mem _ => callees ghost member mem) lines externals mem lookup

end CertiLeanTest.Certify.ArraySelfTail
