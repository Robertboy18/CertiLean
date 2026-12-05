/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Bool
import LeanCodegen.Tactic.Header.LeanFloat
import LeanCodegen.Simulation.Concrete.Laws
import LeanCodegen.EmitC.Text.Basic
import LeanCodegen.Runtime.Ownership
import LeanCodegen.Passes.ElimDead.Observe

/-!
# Instances of general theorems

Each `example` states, exactly, a theorem that a general theorem or a generating command
covers, and proves it from that theorem:

* the `Bool` widenings `toUInt8_toUInt16`, `toUInt8_toUInt32`, `toUInt8_toUInt64`, by the
  theorems of these names that the command `bool_word_lemmas` of `Tactic.Header.Bool` generates;
* the case-tag tests `uint32_word_eq_literal_iff` and `uint64_word_eq_literal_iff` of
  `Simulation.Concrete.Laws`, by `Laws.CaseOperators.bitVec_eq_ofNat_iff` at `w = 32` and `64`;
* `emitLet_reuse_without_header_render` and `emitLet_reuse_with_header_render`, by
  `ConstructorCorrespondence.emitLet_reuse_render` at `updateHeader = false` and `true`;
* `Float.computes_ofUInt8`, `Float.computes_ofUInt16` (`unsigned_small_float_theorem`) and
  `Binary64.ofWord32_unsigned_uint8`, `Binary64.ofWord32_unsigned_uint16`
  (`zero_extended_float_theorem`), stated by hand;
* `State.Covers.transferConstructorField`, the `≤` form of
  `State.OwnershipBalanced.transferConstructorField`, by `State.transferConstructorField_owners`;
* the arm selections `findCtorBody?_some` and `findDefaultBody?_some` of
  `DeadAltsTrace.ClosedCertificate`, `DeadAltsTrace.EnvSafeCertificate` and
  `DeadAltsTrace.ProtectedResources`, by `DeadAltsTrace.Arms.findCtorBody?_some` and
  `DeadAltsTrace.Arms.findDefaultBody?_some` on the arms each of them gives.
-/

namespace LeanCodegenTest.GeneralInstances

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.EmitC LeanCodegen.EmitC.ConstructorCorrespondence
open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators (bitVec_eq_ofNat_iff)

example (b : Bool) : b.toUInt8.toUInt16 = b.toUInt16 :=
  Tactic.Header.Bool.toUInt8_toUInt16 b

example (b : Bool) : b.toUInt8.toUInt32 = b.toUInt32 :=
  Tactic.Header.Bool.toUInt8_toUInt32 b

example (b : Bool) : b.toUInt8.toUInt64 = b.toUInt64 :=
  Tactic.Header.Bool.toUInt8_toUInt64 b

example (value : UInt32) {pivotTag : Nat} (fit : pivotTag < 2 ^ 32) :
    value.toBitVec = (UInt32.ofNat pivotTag).toBitVec ↔ pivotTag = value.toNat := by
  rw [UInt32.toBitVec_ofNat', bitVec_eq_ofNat_iff value.toBitVec fit, UInt32.toNat_toBitVec]

example (value : UInt64) {pivotTag : Nat} (fit : pivotTag < 2 ^ 64) :
    value.toBitVec = (UInt64.ofNat pivotTag).toBitVec ↔ pivotTag = value.toNat := by
  rw [UInt64.toBitVec_ofNat', bitVec_eq_ofNat_iff value.toBitVec fit, UInt64.toNat_toBitVec]

example
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {info : CtorInfo}
    {updateHeader : Bool}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {object allocation : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {freshAssignment reusedAssignment : Surface.Statement}
    {setters statements : List Surface.Statement}
    (hvalue :
      declaration.value =
        .reuse fvarId info updateHeader arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hupdate : updateHeader = false)
    (hallocation :
      Direct.ctorAllocation context info = .ok allocation)
    (hfreshAssignment :
      Direct.assignment declaration allocation =
        .ok freshAssignment)
    (hreusedAssignment :
      Direct.assignment declaration object =
        .ok reusedAssignment)
    (hsetters :
      Direct.ctorSetStatements context
          (.local (Direct.binderName declaration.binderName)
            targetType)
          surfaceArguments =
        .ok setters)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      emittedReuse declaration object.render info false
        surfaceArguments := by
  subst hupdate
  exact emitLet_reuse_render hvalue htype hobject harguments hallocation hfreshAssignment
    (fun h => nomatch h) hreusedAssignment hsetters hemitted

example
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {info : CtorInfo}
    {updateHeader : Bool}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {object allocation tag : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {freshAssignment reusedAssignment : Surface.Statement}
    {setters statements : List Surface.Statement}
    (hvalue :
      declaration.value =
        .reuse fvarId info updateHeader arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hupdate : updateHeader = true)
    (hallocation :
      Direct.ctorAllocation context info = .ok allocation)
    (hfreshAssignment :
      Direct.assignment declaration allocation =
        .ok freshAssignment)
    (htag : Direct.natLiteral context info.cidx = .ok tag)
    (hreusedAssignment :
      Direct.assignment declaration object =
        .ok reusedAssignment)
    (hsetters :
      Direct.ctorSetStatements context
          (.local (Direct.binderName declaration.binderName)
            targetType)
          surfaceArguments =
        .ok setters)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      emittedReuse declaration object.render info true
        surfaceArguments := by
  subst hupdate
  exact emitLet_reuse_render hvalue htype hobject harguments hallocation hfreshAssignment
    (fun _ => ⟨tag, htag⟩) hreusedAssignment hsetters hemitted

section Float

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface} {first : Clight.Ident}

example (a : UInt8) :
    Computes program runtime (FloatHeaderClight.ofUInt8 first) [.int a.toUInt32]
      (.float (Binary64.ofWord32 .unsigned a.toUInt32)) :=
  Tactic.Header.Float.computes_ofUInt8 a

example (a : UInt16) :
    Computes program runtime (FloatHeaderClight.ofUInt16 first) [.int a.toUInt32]
      (.float (Binary64.ofWord32 .unsigned a.toUInt32)) :=
  Tactic.Header.Float.computes_ofUInt16 a

example (a : UInt8) :
    Binary64.ofWord32 .unsigned a.toUInt32 = a.toFloat.toBits :=
  Binary64.ofWord32_unsigned_uint8 a

example (a : UInt16) :
    Binary64.ofWord32 .unsigned a.toUInt32 = a.toFloat.toBits :=
  Binary64.ofWord32_unsigned_uint16 a

end Float

end LeanCodegenTest.GeneralInstances

namespace LeanCodegen.Runtime

example
    (state : State) (roots : List Value)
    (address : Address) (object : HeapObject)
    (objectFields : List Value)
    (usizeFields : List UInt64)
    (scalarBytes : List UInt8)
    (index : Nat) (child : Value)
    (hcovers : state.Covers roots [])
    (hlookup : state.heap address = some object)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hfield : objectFields[index]? = some child)
    (haddress : address < state.next) :
    (state.replaceObject address <|
      object.withObjectField index Value.erased).Covers
        roots [child] := by
  intro candidate candidateObject references hcandidate hreferences
  obtain ⟨oldObject, hold, holdReferences, howners⟩ :=
    State.transferConstructorField_owners state roots address object objectFields usizeFields
      scalarBytes index child hlookup hpayload hfield haddress hcandidate hreferences
  rw [howners]
  exact hcovers candidate oldObject references hold holdReferences

end LeanCodegen.Runtime

namespace LeanCodegen.Runtime

open Lean

open Lean.Compiler.LCNF

-- Was `DeadAltsTrace.ClosedCertificate.findCtorBody?_some`.
example
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate :
      DeadAltsTrace.ClosedCertificate primitives globals limits
        (_scope := scope) trace)
    (fresh : certificate.AmbientFresh ambient)
    (hfind :
      findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate :
            DeadCodeTrace.ClosedCertificate primitives globals limits
              (_scope := scope) bodyTrace,
          findCtorBody? tag targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).findCtorBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩

-- Was `DeadAltsTrace.ClosedCertificate.findDefaultBody?_some`.
example
    {primitives : Primitives}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate :
      DeadAltsTrace.ClosedCertificate primitives globals limits
        (_scope := scope) trace)
    (fresh : certificate.AmbientFresh ambient)
    (hfind :
      findDefaultBody? sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate :
            DeadCodeTrace.ClosedCertificate primitives globals limits
              (_scope := scope) bodyTrace,
          findDefaultBody? targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).findDefaultBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩

-- Was `DeadAltsTrace.EnvSafeCertificate.findCtorBody?_some`.
example
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate : DeadAltsTrace.EnvSafeCertificate trace)
    (fresh : certificate.AmbientFresh ambient)
    (hfind :
      findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate : DeadCodeTrace.EnvSafeCertificate bodyTrace,
          findCtorBody? tag targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).findCtorBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩

-- Was `DeadAltsTrace.EnvSafeCertificate.findDefaultBody?_some`.
example
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (certificate : DeadAltsTrace.EnvSafeCertificate trace)
    (fresh : certificate.AmbientFresh ambient)
    (hfind :
      findDefaultBody? sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        ∃ bodyCertificate : DeadCodeTrace.EnvSafeCertificate bodyTrace,
          findDefaultBody? targetAlts = some targetBody ∧
            bodyCertificate.AmbientFresh ambient ∧
            UsedLocalDecls.Extends start bodyStart ∧
            UsedLocalDecls.Extends bodyFinish finish ∧
            (∀ candidateId,
              bodyTrace.Captured candidateId →
                trace.Captured candidateId) := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, ⟨bodyCertificate, hbodyFresh⟩,
      hstart, hfinish, hcaptured⟩ := (certificate.arms fresh).findDefaultBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, bodyCertificate, htarget, hbodyFresh,
    hstart, hfinish, hcaptured⟩

-- Was `DeadAltsTrace.ProtectedResources.findCtorBody?_some`.
example
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources :
      DeadAltsTrace.ProtectedResources primitives ambient trace)
    (hfind :
      findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        findCtorBody? tag targetAlts = some targetBody ∧
          DeadCodeTrace.ProtectedObservation
            primitives ambient bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧
          UsedLocalDecls.Extends bodyFinish finish := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish, _⟩ :=
    resources.arms.findCtorBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish⟩

-- Was `DeadAltsTrace.ProtectedResources.findDefaultBody?_some`.
example
    {primitives : Primitives}
    {ambient : FVarId → Prop}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources :
      DeadAltsTrace.ProtectedResources primitives ambient trace)
    (hfind :
      findDefaultBody? sourceAlts = some sourceBody) :
    ∃ bodyStart bodyFinish targetBody,
      ∃ bodyTrace :
          DeadCodeTrace bodyStart sourceBody bodyFinish targetBody,
        findDefaultBody? targetAlts = some targetBody ∧
          DeadCodeTrace.ProtectedObservation
            primitives ambient bodyTrace ∧
          UsedLocalDecls.Extends start bodyStart ∧
          UsedLocalDecls.Extends bodyFinish finish := by
  obtain ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish, _⟩ :=
    resources.arms.findDefaultBody?_some hfind
  exact ⟨bodyStart, bodyFinish, targetBody, bodyTrace, htarget, hbody, hstart, hfinish⟩

end LeanCodegen.Runtime
