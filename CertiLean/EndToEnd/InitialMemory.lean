/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.DefinedHeader
public import CertiLean.Program.InitMem.Clight1

/-!
# The initial memory of a C file

`Config.lp64WithFacts_initialMemory_exists`: the assembled file of every LP64 certificate with one
of the two headers of `Config.lp64WithFacts` has an initial memory. It is a statement about the file
(`Program.Certificate.unit`): a program that contains the file has an initial memory when the
initializers of its other definitions are aligned and name its definitions, which a certificate of
the file cannot know.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The file of an LP64 complete-program certificate with the header of
`Config.lp64WithFacts inlineClosure` has an initial memory: by
`Program.Certificate.lp64Clight1_initialMemory_exists` for the Clight1 header and
`Program.Certificate.lp64_initialMemory_exists` for the inline-closure header. -/
theorem Config.lp64WithFacts_initialMemory_exists (inlineClosure : Bool)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {main : Clight.Ident}
    (certificate :
      Program.Certificate moduleName declarationNames output resolved runtime
        LP64ClightContext.context (Config.lp64WithFacts inlineClosure).header main) :
    ∃ memory, Global.initialMemory certificate.unit = some memory := by
  cases inlineClosure with
  | false =>
      exact certificate.lp64Clight1_initialMemory_exists [] (Config.lp64WithFacts false).header_eq
  | true =>
      exact certificate.lp64_initialMemory_exists [] (Config.lp64WithFacts true).header_eq

end CertiLean.EndToEnd
