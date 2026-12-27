/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.CallAt

/-!
# The call check of a covered body at a call table, and covered modules of checked bodies

The covered body check `checkCoveredBody` (`Body/Covered/Check.lean`) takes a call check, which
accepts a call `let` with the borrow flags of the callee and the locals of the arguments. This
module gives the call check of a call table:

* `BodyModule.coveredCall profile module P callee costs`: a call `let y := f xs` of the generated
  function `callee` is accepted when `f` is an ordinary declaration of `P` other than the current
  one, the arguments `xs` are locals and `BodyModule.checkCall` accepts the call at the first
  target of `module` named `f`; it returns the borrow flags of the parameters of the declaration
  `f` of `P`, the locals `xs` and the cost `costs f`. The names are compared by their UTF-8 bytes
  (`Utf8.Name.bytesEq`); the cost is one `BodyModule.checkCall` and one pass over `P` and over the
  targets.
* `BodyModule.coveredCallsChecked`: for every call table whose functions are among the functions
  of the signatures `signatures` (`covers`), where every declaration of `P` with the name of a
  signature is the declaration of its callee (`declaration_eq`) and every signature has the cost
  that `costs` gives its name (`costs_eq`), the call check is `CoveredCallsChecked` at the
  generated function of `callee` and `signatures`, for all programs.
* `CoveredModule.of_checked`: a module whose every body passes `checkCoveredBody` on its owned
  parameters, within a budget at most the cost of its signature, with a `CoveredCallsChecked` call
  check, is a `CoveredModule`, for all programs: one kernel check per body in place of a
  hand-built `CoveredRunReady` derivation.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {functions : Name → Option Clight.Function}

/-- The call check of the call table `module` in the generated function `callee` of the module
`P`: a `let` of a full application `f xs`, where the declaration `f` of `P` resolves to an
ordinary call, the arguments `xs` are the locals `ids`, the call is not a self tail call and
`BodyModule.checkCall` accepts it at the first target named `f`, gives the borrow flags of the
parameters of `f`, `ids` and the cost `costs f`. -/
def BodyModule.coveredCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (costs : Name → Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  match declaration.value with
  | .fap name arguments =>
      match P.find? fun d => Utf8.Name.bytesEq d.name name with
      | some d =>
          match OwnedLocals.ofArguments arguments.toList with
          | some ids =>
              match Direct.requireFunction callee.directContext name with
              | .ok info =>
                  match module.targets.findIdx? fun target =>
                      Utf8.Name.bytesEq target.name name with
                  | some index =>
                      if (match info.callMode with
                          | .ordinary => true
                          | _ => false) &&
                          !Direct.isTailCall callee.directContext (.let declaration next) &&
                          module.checkCall profile P callee index declaration next &&
                          (Direct.isObjectType d.type ||
                            scalarLocal callee.directContext declaration.fvarId) then
                        some (d.params.toList.map (·.borrow), ids, costs name)
                      else none
                  | none => none
              | .error _ => none
          | none => none
      | none => none
  | _ => none

/-- **The call check of a call table is `CoveredCallsChecked`, for all programs.** For a call
table `module` whose functions are functions of the signatures `signatures` (`covers`), and a
module `P` whose declarations with the name of a signature are the declarations of its callee
(`declaration_eq`), and costs `costs` of the signatures (`costs_eq`), every call `let` that
`BodyModule.coveredCall` accepts is a non-tail `CallLet` of a signature, on the locals it returns,
with the parameter types and the result type of the callee, whose parameters have the borrow flags
it returns and whose signature has the cost it returns: `BodyModule.coveredCall` is
`BodyModule.coveredCallAt` at the emitter context and the generated function of `callee`, so this
is `BodyModule.coveredCallsCheckedAt` there. -/
theorem BodyModule.coveredCallsChecked
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {callee : GeneratedCallee program runtime}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {costs : Name → Nat}
    (covers : ∀ name function, functions name = some function →
      CountedSignature.functions signatures name = some function)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (costs_eq : ∀ name signature, signatures name = some signature →
      signature.cost = costs name) :
    CoveredCallsChecked callee.directContext callee.lowered.function signatures
      (module.coveredCall profile P callee costs) :=
  BodyModule.coveredCallsCheckedAt covers declaration_eq costs_eq

/-- **A module whose bodies pass the covered check is a covered module, for all programs.** Let
`signatures` be signatures of the module `P` over `primitives`, with the declarations of their
callees in `P` (`declaration_eq`), answered by no primitive call (`primitive`) and with distinct
parameter names (`distinct`). At a runtime interface with the reference-count layer (`includes`),
the decrement, boxing and literal steps of the primitives, the increment and decrement header
certificates, the projection identifiers, certificate and composites of the generated main
(`lets`) and the literal header certificate (`literals`), when the body of every signature passes
`checkCoveredBody` on its owned parameters within a budget at most the cost of the signature, with
a call check that is `CoveredCallsChecked` at its generated function and `signatures` (`checked`),
the module is a `CoveredModule`
(`checkCoveredBody_sound` at every final headroom, raised to the cost by
`CoveredRunReady.mono`). -/
theorem CoveredModule.of_checked {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (input_eq : program.input = certified.program)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none)
    (distinct : ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (checked : ∀ name signature, signatures name = some signature →
      ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (fuel budget : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures call ∧
        checkCoveredBody signature.callee.directContext call fuel budget
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    CoveredModule projectionIds primitives P signatures where
  input_eq := input_eq
  declaration_eq := declaration_eq
  primitive := primitive
  distinct := distinct
  ready name signature signature_eq frame headroom := by
    obtain ⟨call, fuel, budget, within, calls, body⟩ := checked name signature signature_eq
    have directContext_eq :
        signature.callee.directContext = {
          resolved.context runtimeBoundary with
          currentFunction := signature.callee.declaration.name
          currentParameters := signature.callee.declaration.params } := by
      rw [signature.callee.context_eq, signature.baseContext_eq]
    exact (checkCoveredBody_sound (frame := frame) includes decrementRefinement incrementHeader
      decrementHeader lets ⟨⟨_, directContext_eq⟩, literals.1, literals.2⟩ constructors calls
      headroom
      signature.callee.returnTypesReady body).mono (Nat.add_le_add_left within headroom)

/-- Whether the profile `profile` and `decHeader` have the facts of the arms of the covered check
`checkCoveredBody`: the reference-count layer of the runtime with the header certificate of the
increment declarations (`counts`), the decrement steps of the primitives (`decrement`), the header
certificate of the external decrement declarations (`decHeader`), the projection identifiers,
transparent helpers and composites of the generated main (`projectionHeader`, `emittedProgram`,
`composites`), the box and unbox steps (`boxing`) and the literal steps (`literal`) of the
primitives, the header certificate of `lean_box` (`boxHeader`), the header certificate of the
source-stage `lean_unsigned_to_nat` (`literalHeader`), the constructor layer of the runtime with the
header certificate of `lean_ctor_set` (`constructorLayer`, `setterHeader`), and the scalar-store
layer of the runtime, the scalar setters of the runtime header and the little-endian byte order of
the primitives (`setterLayer`, `setters`, `littleEndian`): fifteen `Option.isSome` tests. -/
def BodyProfile.covered
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))) : Bool :=
  profile.counts.isSome && profile.decrement.isSome && decHeader.isSome &&
    profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
    profile.composites.isSome && profile.boxing.isSome && profile.literal.isSome &&
    profile.boxHeader.isSome && profile.literalHeader.isSome && profile.constructorLayer.isSome &&
    profile.setterHeader.isSome && profile.setterLayer.isSome && profile.setters.isSome &&
    profile.littleEndian.isSome

/-- The facts of the arms of the covered check read from a profile `profile` and a header
certificate `decHeader` that have them (`BodyProfile.covered`), in the order of the premises of
`CoveredModule.of_checked`. -/
theorem BodyProfile.facts_of_covered
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    (covered : profile.covered decHeader = true) :
    RefCountRuntimeLayer.Includes runtime ∧ CertiLean.Runtime.DecrementRefinement primitives ∧
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader) ∧
      Nonempty
        (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader) ∧
      (projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) ∧
      (CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader)) ∧
      (ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little) := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨counts, decrement⟩, decrementSome⟩, projection⟩, emitted⟩, composites⟩,
      boxing⟩, literal⟩, boxHeader⟩, literalHeader⟩, constructorLayer⟩, setterHeader⟩,
      setterLayer⟩, setters⟩, littleEndian⟩ := by
    simpa only [BodyProfile.covered, Bool.and_eq_true] using covered
  obtain ⟨includes, incrementHeader⟩ := (profile.counts.get counts).down
  exact ⟨includes, (profile.decrement.get decrement).down, incrementHeader,
    (decHeader.get decrementSome).down,
    ⟨(profile.projectionHeader.get projection).down, (profile.emittedProgram.get emitted).down,
      (profile.composites.get composites).down, (profile.boxing.get boxing).down,
      (profile.boxHeader.get boxHeader).down⟩,
    ⟨(profile.literal.get literal).down, (profile.literalHeader.get literalHeader).down⟩,
    (profile.constructorLayer.get constructorLayer).down,
    (profile.setterHeader.get setterHeader).down, (profile.setterLayer.get setterLayer).down,
    ⟨profile.setters.get setters⟩, (profile.littleEndian.get littleEndian).down⟩

/-- **A module whose bodies pass the covered check under a profile with its facts is a covered
module, for all programs.** `CoveredModule.of_checked` with the facts of the arms of the check
read from a profile `profile` and a header certificate `decHeader` that have them
(`BodyProfile.covered`). -/
theorem CoveredModule.of_profile {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (covered : profile.covered decHeader = true)
    (input_eq : program.input = certified.program)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none)
    (distinct : ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (checked : ∀ name signature, signatures name = some signature →
      ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (fuel budget : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures call ∧
        checkCoveredBody signature.callee.directContext call fuel budget
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    CoveredModule projectionIds primitives P signatures := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
    constructors⟩ := BodyProfile.facts_of_covered covered
  exact CoveredModule.of_checked input_eq declaration_eq primitive distinct includes
    decrementRefinement incrementHeader decrementHeader lets literals constructors checked

/-- **Signatures of the generated callees of a module, for all programs.** Let every declaration
`d` of the module `P`, whose names are distinct (`nodup`) and whose parameter names are distinct
(`distinct`), have a generated callee of `d` emitted in the context of the function section, whose
lowered function `functions` maps the name of `d` to, and which satisfies `good` (`callees`). Let
`functions` map only names of declarations of `P` (`mapped`) and no primitive call answer such a
name (`primitive`). Then the signatures that map the name of each declaration of `P` to such a
callee at the cost `costs` of the name, and no other name, have the callees' declarations in `P`,
no primitive name, distinct parameter names, callees with `good` of their own name and cost, and
the functions of `functions`, and every callee they hold is the callee of a declaration of `P`. -/
theorem CountedSignature.exists_of_callees {P : List (Decl .impure)} (costs : Name → Nat)
    (good : GeneratedCallee program runtime → Prop)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧ good callee)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Name → Option (CountedSignature certified program runtime),
      (∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration) ∧
      (∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → signatures name = none) ∧
      (∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup) ∧
      (∀ name signature, signatures name = some signature →
        signature.cost = costs name ∧ signature.callee.declaration.name = name ∧
          good signature.callee) ∧
      (∀ name function, functions name = some function →
        CountedSignature.functions signatures name = some function) ∧
      (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
        signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
        functions d.name = some signature.callee.lowered.function) ∧
      ∀ name signature, signatures name = some signature → signature.callee.declaration ∈ P := by
  classical
  have choice := fun d (mem : d ∈ P) => Classical.choose_spec (callees d mem)
  obtain ⟨signatures, signatures_eq⟩ :
      ∃ signatures : Name → Option (CountedSignature certified program runtime), ∀ name,
        signatures name =
          if named : ∃ d, d ∈ P ∧ d.name = name then
            some ⟨Classical.choose (callees _ (Classical.choose_spec named).1),
              (choice _ (Classical.choose_spec named).1).2.1, costs name, fun _ => 0⟩
          else none :=
    ⟨_, fun _ => rfl⟩
  have signature_eq : ∀ {name signature}, signatures name = some signature →
      ∃ (d : Decl .impure) (mem : d ∈ P), d.name = name ∧
        signature = ⟨Classical.choose (callees d mem), (choice d mem).2.1, costs name,
          fun _ => 0⟩ := by
    intro name signature some_eq
    rw [signatures_eq] at some_eq
    split at some_eq
    · next named =>
        exact ⟨Classical.choose named, (Classical.choose_spec named).1,
          (Classical.choose_spec named).2, (Option.some.inj some_eq).symm⟩
    · cases some_eq
  have declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration := by
    intro name signature some_eq other otherMem named
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
    exact Source.eq_of_mem_of_name_eq nodup otherMem mem named
  have costs_eq : ∀ name signature, signatures name = some signature →
      signature.cost = costs name := by
    intro name signature some_eq
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    rfl
  have covers : ∀ name function, functions name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := mapped name function lookup
    have named : ∃ d', d' ∈ P ∧ d'.name = d.name := ⟨d, mem, rfl⟩
    have pick : ∀ d' (member : d' ∈ P), d' = d →
        (Classical.choose (callees d' member)).lowered.function = function := by
      intro d' member same
      subst d'
      exact (Option.some.inj (lookup.symm.trans (choice d member).2.2.1)).symm
    unfold CountedSignature.functions
    rw [signatures_eq, dite_eq_left named]
    exact congrArg some (pick _ (Classical.choose_spec named).1 (Source.eq_of_mem_of_name_eq nodup
      (Classical.choose_spec named).1 mem (Classical.choose_spec named).2))
  refine ⟨signatures, declaration_eq, ?primitive, ?distinct, ?good, covers, ?members, ?member⟩
  case member =>
    intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
    exact mem
  case primitive =>
    intro name arguments state finalState result call
    rw [signatures_eq, dite_eq_right]
    rintro ⟨d, mem, named⟩
    exact primitive name arguments state finalState result call d mem named
  case distinct =>
    intro name signature some_eq
    obtain ⟨d, mem, -, rfl⟩ := signature_eq some_eq
    dsimp only
    rw [(choice d mem).1]
    exact distinct d mem
  case good =>
    intro name signature some_eq
    obtain ⟨d, mem, rfl, rfl⟩ := signature_eq some_eq
    refine ⟨rfl, ?_, (choice d mem).2.2.2⟩
    dsimp only
    rw [(choice d mem).1]
  case members =>
    intro d mem
    have named : ∃ d', d' ∈ P ∧ d'.name = d.name := ⟨d, mem, rfl⟩
    refine ⟨_, (signatures_eq d.name).trans (dite_eq_left named), ?_, rfl, ?_⟩
    · dsimp only
      rw [(choice _ (Classical.choose_spec named).1).1]
      exact Source.eq_of_mem_of_name_eq nodup (Classical.choose_spec named).1 mem
        (Classical.choose_spec named).2
    · exact (congrArg functions (Classical.choose_spec named).2).symm.trans
        (choice _ (Classical.choose_spec named).1).2.2.1

/-- **A module whose declarations have generated callees whose bodies pass the covered check has
covered signatures, for all programs.** Let every declaration `d` of the module `P`, whose names
are distinct (`nodup`) and whose parameter names are distinct (`distinct`), have a generated callee
of `d` emitted in the context of the function section, whose lowered function `functions` maps the
name of `d` to, and whose body passes `checkCoveredBody` on its owned parameters with the call check
of the call table `module` at the costs `costs`, within a budget at most `costs d.name`
(`callees`). Let `functions` map only names of declarations of `P` (`mapped`) and no primitive call
answer such a name (`primitive`). Then, at the facts of `CoveredModule.of_checked`, the signatures
that map the name of each declaration of `P` to a callee of it at its cost whose lowered function
`functions` maps the name to, and no other name, make `P` a `CoveredModule`, and every name they
map is the name of a declaration of `P`, at its cost (`CountedSignature.exists_of_callees`): the call table is fixed before the signatures, and the
calls it accepts are calls of the signatures (`BodyModule.coveredCallsChecked`). -/
theorem CoveredModule.exists_of_callees {P : List (Decl .impure)}
    (callProfile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (costs : Name → Nat)
    (input_eq : program.input = certified.program)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs d.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile P callee costs) fuel budget
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little) :
    ∃ signatures : Name → Option (CountedSignature certified program runtime),
      CoveredModule projectionIds primitives P signatures ∧
        (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function) ∧
        ∀ name signature, signatures name = some signature →
          (∃ d ∈ P, d.name = name) ∧ signature.cost = costs name := by
  obtain ⟨signatures, declaration_eq, primitive, distinct, good, covers, members, member⟩ :=
    CountedSignature.exists_of_callees (certified := certified) costs
      (fun callee => ∃ fuel budget, budget ≤ costs callee.declaration.name ∧
        checkCoveredBody callee.directContext (module.coveredCall callProfile P callee costs) fuel
          budget (CertiLean.Runtime.ownedArguments
            (callee.declaration.params.toList.map (·.borrow))
            (callee.declaration.params.toList.map (·.fvarId))) callee.code = true)
      (fun d mem => by
        obtain ⟨callee, rfl, base, lookup, checked⟩ := callees d mem
        exact ⟨callee, rfl, base, lookup, checked⟩)
      nodup mapped primitive distinct
  refine ⟨signatures, CoveredModule.of_checked input_eq declaration_eq primitive distinct includes
    decrementRefinement incrementHeader decrementHeader lets literals constructors ?_, members,
    fun name signature some_eq => ⟨⟨_, member name signature some_eq,
      (good name signature some_eq).2.1⟩, (good name signature some_eq).1⟩⟩
  intro name signature some_eq
  obtain ⟨cost_eq, name_eq, fuel, budget, within, body⟩ := good name signature some_eq
  refine ⟨module.coveredCall callProfile P signature.callee costs, fuel, budget, ?_,
    BodyModule.coveredCallsChecked covers declaration_eq fun name signature some_eq =>
      (good name signature some_eq).1, body⟩
  rw [cost_eq, ← name_eq]
  exact within

end CertiLean.CompCert.V318.Concrete.Runtime
