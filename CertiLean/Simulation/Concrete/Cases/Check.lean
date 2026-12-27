/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.Body
public import CertiLean.Simulation.Concrete.StraightLine.Check

import all Lean.Compiler.LCNF.Basic

/-!
# Deciding the shape of bodies with ifs and switches on bytes

`CasesLineReady.check directContext` is a Boolean test of the shape that
`CasesLineReady directContext` certifies: `let`s that `StraightLineReady`
accepts (`StraightLineReady.letValueReady`), `cases` blocks whose discriminant
has the type `UInt8` in `directContext`, with every arm again of that shape,
and `return`s. The test recurses structurally through the alternatives
(`checkAlternatives`, `checkAlternativeList`, `checkAlternative`), so the
kernel reduces it on a closed body; `isUInt8` compares the name of the discriminant's type with
`UInt8` by the UTF-8 bytes of its components (`EmitC.Utf8.Name.bytesEq`), so that reduction compares
no two strings. `CasesLineReady.of_check` shows it
sound: whether a block becomes a C `if` or a C `switch`
(`caseAlternativesUseSwitch`) selects the constructor of the certificate.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace CasesLineReady

/-- Whether a type lookup found the impure type `UInt8`. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesEq`), no comparison of two strings. -/
def isUInt8 : Option Expr → Bool
  | some (.const name []) => EmitC.Utf8.Name.bytesEq name ``UInt8
  | _ => false

/-- A type lookup that `isUInt8` accepts found the impure type `UInt8`. -/
theorem eq_of_isUInt8 {type? : Option Expr} (checked : isUInt8 type? = true) :
    type? = some ImpureType.uint8 := by
  unfold isUInt8 at checked
  split at checked
  next name => rw [EmitC.Utf8.Name.bytesEq_iff.mp checked]; rfl
  next => cases checked

mutual

/--
Whether a body is made of the `let`s of `StraightLineReady.letValueReady`,
`cases` blocks on a discriminant of type `UInt8` in `directContext` whose
arms pass the test, and `return`s.
-/
def check (directContext : Direct.Context) : Code .impure → Bool
  | .return _ => true
  | .let declaration next =>
      StraightLineReady.letValueReady declaration && check directContext next
  | .cases (.mk _ _ discriminant alternatives) =>
      isUInt8 (directContext.localType discriminant) &&
        checkAlternatives directContext alternatives
  | _ => false

/-- Whether the arm of every alternative passes `check`. -/
def checkAlternatives (directContext : Direct.Context) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => checkAlternativeList directContext alternatives

/-- Whether the arm of every alternative of a list passes `check`. -/
def checkAlternativeList (directContext : Direct.Context) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      checkAlternative directContext alternative &&
        checkAlternativeList directContext alternatives

/-- Whether the arm of an alternative passes `check`. -/
def checkAlternative (directContext : Direct.Context) : Alt .impure → Bool
  | .alt _ _ code _ => check directContext code
  | .ctorAlt _ code _ => check directContext code
  | .default code => check directContext code

end

mutual

/-- A body that passes `check` is certified by `CasesLineReady`. -/
theorem of_check {directContext : Direct.Context} :
    ∀ {code : Code .impure}, check directContext code = true →
      CasesLineReady directContext code
  | .return fvarId, _ => .return fvarId
  | .let declaration next, checked => by
      simp only [check, Bool.and_eq_true] at checked
      obtain ⟨valueReady, nextChecked⟩ := checked
      have nextReady := of_check nextChecked
      unfold StraightLineReady.letValueReady at valueReady
      split at valueReady
      · next value => exact .erased value valueReady nextReady
      · next literal value =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valueReady
          exact .natural value valueReady.1 valueReady.2 nextReady
      · next literal _ value =>
          exact .scalar value (LiteralLowering.isScalarLiteral_iff.mp valueReady) nextReady
      · cases valueReady
  | .cases (.mk typeName resultType discriminant ⟨alternatives⟩), checked => by
      simp only [check, checkAlternatives, Bool.and_eq_true] at checked
      obtain ⟨discriminantType, armsChecked⟩ := checked
      have armsReady := of_checkAlternativeList armsChecked
      cases route : caseAlternativesUseSwitch alternatives
      · exact .scalarIf (eq_of_isUInt8 discriminantType) route armsReady
      · exact .scalarSwitch (eq_of_isUInt8 discriminantType) route armsReady
  | .fun .., checked | .jp .., checked | .jmp .., checked | .unreach .., checked
  | .oset .., checked | .uset .., checked | .sset .., checked | .setTag .., checked
  | .inc .., checked | .dec .., checked | .del .., checked => by
      simp [check] at checked

/-- The arm of every alternative of a list that passes `checkAlternativeList` is certified. -/
theorem of_checkAlternativeList {directContext : Direct.Context} :
    ∀ {alternatives : List (Alt .impure)},
      checkAlternativeList directContext alternatives = true →
        ∀ alternative ∈ alternatives, CasesLineReady directContext alternative.getCode
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [checkAlternativeList, Bool.and_eq_true] at checked
      have headReady := of_checkAlternative checked.1
      have tailReady := of_checkAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headReady
      · exact tailReady alternative member

/-- The arm of an alternative that passes `checkAlternative` is certified. -/
theorem of_checkAlternative {directContext : Direct.Context} :
    ∀ {alternative : Alt .impure}, checkAlternative directContext alternative = true →
      CasesLineReady directContext alternative.getCode
  | .alt _ _ code _, checked => of_check (code := code) checked
  | .ctorAlt _ code _, checked => of_check (code := code) checked
  | .default code, checked => of_check (code := code) checked

end

end CasesLineReady

end CertiLean.CompCert.V318.Concrete.Runtime
