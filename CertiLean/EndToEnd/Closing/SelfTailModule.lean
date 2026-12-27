/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.Simulation.Concrete.SelfTail.ModuleKnot

/-!
# Self tail recursive bodies in a module

This module takes self tail recursive bodies in a module, alone or with other declarations, each
certified on the module route (`ReadyCallee`) (`selfTailsModuleCallRefines_at`): every self tail recursive declaration is a module
callee by `ModuleCallee.ofSelfTailIn`, whose knot is the induction over the closed calls of the
module that refines the calls of the other declarations and runs the self tail recursive ones from
the start of their functions at once (`SelfTailCallee.moduleCallRun_of_closedCall`), and the
bodies of the module refine by `bodiesRefine_of_selfTail`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/--
**The members of a module with self tail recursive members refine under its closed calls, in
every runtime interface (compiler IR → C refinement).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input` (as for inputs of one evaluation), with pairwise different names (`namesNodup`), `links` a
list of extern names with Clight functions, each the function of a header-table body or of a
narrow conversion (`Header.ExternLink`), and no member named by a modeled extern (`notExtern`).
Let `tails` be self tail callees, each with the declaration of a member (`tailsMem`), the base
context of `input`'s program certificate (`baseContext_eq`), its Clight function under the function
map `moduleLinkedFunctions members links` (`tailLookup`) and its body certified at `tails = true`
in the module `members.map Input.declaration` at that map, the runtime `runtime` at
`projectionIds` and the top-half primitives with the partial applications at the arities of the
module (`tailsReady`); let the declaration of every member that no tail names be a `ReadyCallee`
of the module at that map (`callees`). Then for every member `member` whose declaration has the
body `member.code` (`value`) and whose name the map sends to its Clight function (`lookup`), that
function refines the body under the closed calls of the module (`ModuleCallRefinesAt`). The
bodies of the module refine by `bodiesRefine_of_selfTail`; the primitive calls refine over the
linked map as in `moduleCallRefines_linked_at`.
-/
theorem selfTailsModuleCallRefines_at {input : Input} {members : List Input}
    (runtime : Concrete.Runtime.Interface)
    (tails : List (SelfTailCallee input.program runtime))
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (namesNodup : (members.map fun member => member.declaration.name).Nodup)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (tailsMem : ∀ f ∈ tails, ∃ member ∈ members, member.declaration = f.callee.declaration)
    (baseContext_eq :
      ∀ f ∈ tails, f.callee.baseContext = input.resolved.context input.runtime)
    (tailLookup :
      ∀ f ∈ tails, moduleLinkedFunctions members links f.callee.declaration.name =
        some f.callee.lowered.function)
    (callees :
      ∀ member ∈ members, (∀ f ∈ tails, member.declaration.name ≠ f.callee.declaration.name) →
        Nonempty
          (ReadyCallee input.programCertificate input.program runtime projectionIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (tailsReady :
      ∀ f ∈ tails,
        CalleeBodyReadyWith input.programCertificate input.program runtime projectionIds
          (members.map Input.declaration)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (moduleLinkedFunctions members links) f.callee false [] [] true false f.callee.code)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code := by
  have same :
      ∀ (list : List Input), (list.map fun member => member.declaration.name).Nodup →
        ∀ one ∈ list, ∀ other ∈ list, other.declaration.name = one.declaration.name →
          other = one := by
    intro list
    induction list with
    | nil => intro _ one oneMem; cases oneMem
    | cons head tail ih =>
      intro nodup one oneMem other otherMem named
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp otherMem with rfl | otherTail <;>
        rcases List.mem_cons.mp oneMem with rfl | oneTail
      · rfl
      · exact (nodup.1 (List.mem_map.mpr ⟨one, oneTail, named.symm⟩)).elim
      · exact (nodup.1 (List.mem_map.mpr ⟨other, otherTail, named⟩)).elim
      · exact ih nodup.2 one oneTail other otherTail named
  have unique :
      ∀ f ∈ tails, ∀ d ∈ members.map Input.declaration, d.name = f.callee.declaration.name →
        d = f.callee.declaration := by
    intro f tail d declarationMem named
    obtain ⟨one, oneMem, oneEq⟩ := tailsMem f tail
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    rw [← oneEq] at named ⊢
    rw [same members namesNodup one oneMem other otherMem named]
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have tailNotExtern : ∀ f ∈ tails, f.callee.declaration.name ∉ Source.primNames := by
    intro f tail
    obtain ⟨one, oneMem, oneEq⟩ := tailsMem f tail
    rw [← oneEq]
    exact notExtern one oneMem
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or] at callees tailsReady tailLookup lookup
  have primitiveRuns :
      CallsRefine input.program runtime projectionIds (members.map Input.declaration)
        (fun name => (moduleFunctions members name).or (links.lookup name))
        Source.Model.prims.call :=
    CallsRefine.or
      (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
        moduleFunctions_eq_none_of_mem_primNames notExtern
          (Source.Model.Prim.mem_primNames primitive))
      ((Header.callsRefine_externLinks input.programCertificate input.program rfl header runtime
        projectionIds linked undeclared).mono fun _ _ _ _ _ call => call)
  have primitiveBoth := CallsRefineWith.both (primsCall_outside undeclared) primitiveRuns
  have bodies :=
    bodiesRefine_of_selfTail (certified := input.programCertificate)
      (primitives :=
        Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
      tails rfl baseContext_eq tailLookup unique
      (fun f tail _ _ _ _ => Source.Model.Prim.not_of_not_mem (tailNotExtern f tail))
      (fun d declarationMem distinct => Classical.choice (by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        obtain ⟨readyOther⟩ := callees other otherMem distinct
        exact ⟨readyOther.entriesCallee rfl⟩))
      primitiveBoth tailsReady
  have both :=
    callsRefineWith_closeCalls
      (run := BothRun (ClightCallRun input.program runtime projectionIds)
        (members.map Input.declaration))
      (fun _ _ _ _ _ _ _ _ weaken ran => BothRun.mono ran weaken) primitiveBoth bodies
  intro arguments state entryState result bodyState typed bound execution
  have boundWithCall :=
    (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (members.map Input.declaration))))
      (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).symm.trans bound
  by_cases tailed : ∃ f ∈ tails, member.declaration.name = f.callee.declaration.name
  · obtain ⟨f, tail, named⟩ := tailed
    rcases (bodies _ (fun _ _ _ _ _ call => call) both member.declaration
        (List.mem_map_of_mem mem) member.code value member.function lookup arguments state
        entryState result bodyState typed boundWithCall execution).2 with
      ⟨d, dMem, dNamed, ran⟩ | ⟨distinct, _⟩
    · obtain rfl : d = member.declaration :=
        (unique f tail d dMem (dNamed.trans named)).trans
          (unique f tail member.declaration (List.mem_map_of_mem mem) named).symm
      exact ran
    · exact (distinct _ (List.mem_map_of_mem mem) rfl).elim
  · obtain ⟨callee⟩ := callees member mem fun f tail named => tailed ⟨f, tail, named⟩
    exact (callee.entriesCallee rfl).bodyRefines (fun _ _ _ _ _ call => call)
      (both.imp fun _ _ _ _ _ _ _ ran => ran.1) (both.imp fun _ _ _ _ _ _ _ ran => ran.2)
      member.code value member.function lookup arguments state entryState result bodyState typed
      boundWithCall execution

end Closing

end CertiLean.EndToEnd
