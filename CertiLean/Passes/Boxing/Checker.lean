/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Check
public import CertiLean.Passes.Boxing.Basic

/-!
# An executable checker for the explicit-boxing input contract

`checkExplicitBoxingDecl` decides the input contract `ExplicitBoxingDeclReady` of
`Passes.Boxing.Basic` for one impure declaration: it runs `checkDecl` for `DeclReady`, then
walks the body and returns a proof of `ExplicitBoxingCodeReady`, or the first form that the
pinned `explicitBoxing` pass treats as unreachable (`box`, `unbox` or `isShared` let values,
object updates, tag updates, reference counting or deletion). Fuel only bounds the
recursion; when it runs out the checker rejects. `validateExplicitBoxingInput` is its
Boolean result, and `validateExplicitBoxingInput_sound` shows that `true` implies
`ExplicitBoxingDeclReady`. This module proves soundness only, not that every ready
declaration is accepted.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

/-- Why `checkExplicitBoxingDecl` rejected a declaration. -/
inductive ExplicitBoxingCheckError where
  | readiness (error : CheckError)
  | outOfFuel
  | unsupportedLetValue
  | unsupportedCode

/-- Decide `ExplicitBoxingLetReady` for one let value. -/
def checkExplicitBoxingLetValue (value : LetValue .impure) :
    Except ExplicitBoxingCheckError
      (PLift (ExplicitBoxingLetReady value)) :=
  match value with
  | .lit _
  | .erased
  | .fvar _ _
  | .ctor _ _
  | .oproj _ _
  | .uproj _ _
  | .sproj _ _ _
  | .fap _ _
  | .pap _ _
  | .reset _ _
  | .reuse _ _ _ _ =>
      .ok ⟨by simp [ExplicitBoxingLetReady]⟩
  | .box _ _
  | .unbox _
  | .isShared _ =>
      .error .unsupportedLetValue

private def checkExplicitBoxingAlt
    (alt : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except ExplicitBoxingCheckError
          (PLift (ExplicitBoxingCodeReady code))) :
    Except ExplicitBoxingCheckError
      (PLift (ExplicitBoxingAltReady alt)) := do
  match halt : alt with
  | .ctorAlt _ code =>
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .constructor hcode⟩
  | .default code =>
      let ⟨hcode⟩ ← checkCode code
      return ⟨halt.symm ▸ .default hcode⟩

private def checkExplicitBoxingAlts
    (checkCode :
      (code : Code .impure) →
        Except ExplicitBoxingCheckError
          (PLift (ExplicitBoxingCodeReady code))) :
    (alts : List (Alt .impure)) →
      Except ExplicitBoxingCheckError
        (PLift (∀ alt ∈ alts, ExplicitBoxingAltReady alt))
  | [] => .ok ⟨fun _ hmem => nomatch hmem⟩
  | alt :: alts => do
      let ⟨hhead⟩ ← checkExplicitBoxingAlt alt checkCode
      let ⟨htail⟩ ← checkExplicitBoxingAlts checkCode alts
      return ⟨fun candidate hmem =>
        match List.mem_cons.mp hmem with
        | .inl heq => heq ▸ hhead
        | .inr hmem => htail candidate hmem⟩

/--
Decide `ExplicitBoxingCodeReady` for impure code within `fuel` nested nodes. A successful
result is a proof over Lean's `Code .impure`; running out of fuel rejects.
-/
@[no_expose] def checkExplicitBoxingCodeWithFuel :
    (fuel : Nat) → (code : Code .impure) →
      Except ExplicitBoxingCheckError
        (PLift (ExplicitBoxingCodeReady code))
  | 0, _ => .error .outOfFuel
  | fuel + 1, code => do
      match hcode : code with
      | .let decl next =>
          let ⟨hvalue⟩ ← checkExplicitBoxingLetValue decl.value
          let ⟨hnext⟩ ← checkExplicitBoxingCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .letDecl hvalue hnext⟩
      | .jp decl next =>
          let ⟨hbody⟩ ← checkExplicitBoxingCodeWithFuel fuel decl.value
          let ⟨hnext⟩ ← checkExplicitBoxingCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .joinPoint hbody hnext⟩
      | .jmp _ _ =>
          return ⟨hcode.symm ▸ .jump⟩
      | .cases caseInfo =>
          let ⟨halts⟩ ←
            checkExplicitBoxingAlts
              (fun nested => checkExplicitBoxingCodeWithFuel fuel nested)
              caseInfo.alts.toList
          return ⟨hcode.symm ▸ .cases halts⟩
      | .return _ =>
          return ⟨hcode.symm ▸ .return⟩
      | .unreach _ =>
          return ⟨hcode.symm ▸ .unreachable⟩
      | .uset _ _ _ next =>
          let ⟨hnext⟩ ← checkExplicitBoxingCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .usizeSet hnext⟩
      | .sset _ _ _ _ _ next =>
          let ⟨hnext⟩ ← checkExplicitBoxingCodeWithFuel fuel next
          return ⟨hcode.symm ▸ .scalarSet hnext⟩
      | .oset _ _ _ _
      | .setTag _ _ _
      | .inc _ _ _ _ _
      | .dec _ _ _ _ _ _
      | .del _ _ =>
          .error .unsupportedCode

/--
Decide `ExplicitBoxingDeclReady` for one declaration: `checkDecl` for `DeclReady`, then
`checkExplicitBoxingCodeWithFuel` with fuel `codeFuel code + 1` for a code body.
-/
def checkExplicitBoxingDecl
    (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) :
    Except ExplicitBoxingCheckError
      (PLift (ExplicitBoxingDeclReady globals limits decl)) := do
  let ⟨hready⟩ ←
    (checkDecl globals limits decl).mapError ExplicitBoxingCheckError.readiness
  match hvalue : decl.value with
  | .extern _ =>
      return ⟨{
        ready := hready
        passOrder := by
          simp [ExplicitBoxingDeclValueReady, hvalue]
      }⟩
  | .code code =>
      let ⟨hpass⟩ ← checkExplicitBoxingCodeWithFuel (codeFuel code + 1) code
      return ⟨{
        ready := hready
        passOrder := by
          simpa [ExplicitBoxingDeclValueReady, hvalue] using hpass
      }⟩

/-- Whether `checkExplicitBoxingDecl` accepts the declaration. -/
def validateExplicitBoxingInput
    (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) : Bool :=
  match checkExplicitBoxingDecl globals limits decl with
  | .ok _ => true
  | .error _ => false

/-- A declaration accepted by `validateExplicitBoxingInput` satisfies `ExplicitBoxingDeclReady`. -/
theorem validateExplicitBoxingInput_sound
    {globals : GlobalInfo} {limits : RuntimeLimits} {decl : Decl .impure}
    (h : validateExplicitBoxingInput globals limits decl = true) :
    ExplicitBoxingDeclReady globals limits decl := by
  cases hcheck : checkExplicitBoxingDecl globals limits decl with
  | error error =>
      simp [validateExplicitBoxingInput, hcheck] at h
  | ok certificate =>
      exact certificate.down

end CertiLean
