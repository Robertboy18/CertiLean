/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Concrete.Body.ScalarHeapPost
public import CertiLean.EndToEnd.Closing.Scalar.Shaped
public import CertiLean.EndToEnd.EntryCheck.Callees
public import CertiLean.Simulation.Concrete.Body.Scalar.Member
public import CertiLean.Simulation.Concrete.Body.StoreFree
public import CertiLean.Simulation.Concrete.Heap.ShapeKeeping

/-!
# The closing theorems of calls of members with scalar and `size_t` field reads

`Closing.Input.scalarMemberTailCallRefines_of_memberClaims`: over the checked program of an input
evaluated with the inline-closure header, a body `let y := g x₁ … xₙ; return y` that passes
`BodyModule.checkMemberTail` for a module of members, each of whose Clight functions refines its
body from the parameter shapes and claims of its name (`MemberCallRefines` to `True` at the module
of the members, which a member need not have from the shaped route), refines in the model of the
closed calls of the members (`ScalarShapedCallRefines`, compiler IR → C refinement):
`BodyModule.checkMemberTail_sound` gives `ScalarShapedReady` with the empty call table, and
`ScalarShapedReady.scalarShapedCallRefines` closes it at the module of the members. The member
claims come from `ScalarShapedCallRefinesWith.memberCallRefines` for the claims of the shaped route,
and from `MemberCallRefines.weaken` for the claims from and to `ScalarHeapReady`.

`MemberCallRefines.weaken`: a member claim to a postcondition is one to every weaker one.

`Closing.Input.scalarMemberCallRefines`: a body that passes `BodyModule.validateScalarShaped` with
no calls of members and a call table over links to header-row functions and conversions
(`Header.ExternLink`), whose nodes are those of the contract route
(`ScalarShapedWitness.contractLine`) and whose `let` values allocate no object with a scalar area,
in a module whose bodies allocate none (`scalarFreeModule`), refines from and to `ScalarHeapReady`
(`MemberCallRefines ScalarHeapReady`, by `BodyModule.memberCallRefines`): the claim of a member
that a `memberLet` node asks.

`Closing.Input.memberCallsOf`: the calls of members (`MemberCalls … counted`) of a module of
inputs, at a call table of some of them (`callees`), from a shape signature that
`checkModuleKeeping` accepts, with the callees unchecked when `counted = false`, and the claims
`MemberCallRefinesWith (ScalarCallReady counted) (scalarMemberPost counted)` of the callees; at
`counted = false` the closed calls of the callees keep the heap, as their bodies pass
`storeFreeBodies` (`Source.closedCall_heap_eq`, at the names `readNames callees` of the callees and
the header rows, `readNames_primKeeps`), and the heap below `next` (`closeCallsAt_heapBelowNext`).
The function that `moduleFunctions callees` gives a name is that of the callee with the declaration
of that name (`moduleFunctions_member`).

The results hold for every input, module of members, shape signature, shape context and claim
context.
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
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext ShapeSignature CallsShaped
  checkModuleKeeping closedCall_callsShaped_keeping)

/-- **Partial applications keep `ScalarFreeKept`.** Replacing the partial applications of
primitives that keep it by the concrete one (`closurePartialApply`) keeps it: the closure is
allocated at the frontier and is no constructor (`closurePartialApply_iff`,
`ScalarFreeKept.allocate`). -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsScalarFree.withPartialApply
    {primitives : CertiLean.Runtime.Primitives} (keep : primitives.KeepsScalarFree)
    (globals : GlobalInfo) : (primitives.withPartialApply globals).KeepsScalarFree :=
  { keep with
    partialApply := fun step => by
      obtain ⟨_, _, _, _, rfl, _⟩ := CertiLean.Runtime.closurePartialApply_iff.mp step
      exact ScalarFreeKept.allocate _ fun _ _ _ payload => nomatch payload }

/-- The closed calls of a module `P` whose bodies pass `scalarFreeModule` over the top-half
primitives keep `ScalarFreeKept` (`Primitives.KeepsScalarFree.closed` at
`Source.Model.keepsScalarFree.withPartialApply`), for every such module. -/
theorem _root_.CertiLean.Source.Model.closeCalls_keepsScalarFree {P : List (Decl .impure)}
    (checked : scalarFreeModule P = true) :
    (Source.Model.prims.closeCalls P).KeepsScalarFree :=
  (Source.Model.keepsScalarFree.withPartialApply (GlobalInfo.ofDecls P)).closed
    (scalarFreeModule_sound checked) fun _ _ _ _ _ call => call

/-- **Weakening the postcondition of a member claim.** A Clight function that refines a body from
`ScalarHeapReady` to `post` (`MemberCallRefines post`) refines it to every `weakerPost` that `post`
implies (`FundefCallRunWith.weaken`). For every postcondition, program, runtime, module and body. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.MemberCallRefines.weaken
    {post weakerPost : BlockAllocation → Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      MemberCallRefines post program runtime projectionIds primitives shapes claims P function
        declaration code)
    (keep : ∀ allocation sourceState memory,
      post allocation sourceState memory → weakerPost allocation sourceState memory) :
    MemberCallRefines weakerPost program runtime projectionIds primitives shapes claims P function
      declaration code :=
  fun arguments state entryState bodyState result typed shaped claimed below bound execution =>
    (refines arguments state entryState bodyState result typed shaped claimed below bound
      execution).weaken keep id

namespace Closing

/-- `readNames callees name`: `name` has a header row (`Source.rowOf?`) or is the name of the
declaration of one of the inputs `callees` (`moduleFunctions`): the names whose calls the bodies of
the callees may make in `storeFreeBodies`. -/
def readNames (callees : List Input) (name : Name) : Bool :=
  (Source.rowOf? name).isSome || (moduleFunctions callees name).isSome

/-- The function that `moduleFunctions callees` gives a name is that of a callee whose declaration
is the declaration of the module of the members with that name, when the declarations of the
members have distinct names (`nodup`) and the callees are members (`subset`). For every list of
members and callees. -/
theorem moduleFunctions_member {members callees : List Input}
    (nodup : (members.map (·.declaration.name)).Nodup)
    (subset : ∀ callee ∈ callees, callee ∈ members) {name : Name} {function : Clight.Function}
    (found : moduleFunctions callees name = some function) {d : Decl .impure}
    (mem : d ∈ members.map Input.declaration) (named : d.name = name) :
    ∃ callee ∈ callees, callee.function = function ∧ callee.declaration = d := by
  obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp mem
  subst named
  unfold moduleFunctions at found
  rw [EmitC.Utf8.Name.bytesBEq_eq] at found
  obtain ⟨callee, calleeFound, rfl⟩ := Option.map_eq_some_iff.mp found
  have calleeMem := List.mem_of_find?_eq_some calleeFound
  have calleeNamed := List.find?_some calleeFound
  obtain rfl := eq_of_mem_of_map_nodup nodup (subset callee calleeMem) memberMem
    (beq_iff_eq.mp calleeNamed)
  exact ⟨callee, calleeMem, rfl, rfl⟩

namespace Input

/--
**The closing theorem of a tail call of a member, from the claims of the members (claim level
1).** Let `input` be an input evaluated with the inline-closure header (`inline`), and `members`
inputs with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`),
each of whose Clight functions refines its body, in the model of the closed calls of
`members.map Input.declaration` over the top-half primitives, from `ScalarHeapReady` and the
parameter shapes `signature.locals` and the parameter claims `memberClaims` of its name
(`memberRefines`, `MemberCallRefines` to `True`). For every generated callee with the base
context, declaration, body and lowering of the input, every shape context `shapes` and claim
context `claims`, call table `module` over `moduleFunctions members` and position `index` such
that the body passes `BodyModule.checkMemberTail` for the profile `BodyProfile.header` at the
arities of the module (`checked`), the Clight function of the input refines its body in the
model of the closed calls of the members, from every caller memory with `ScalarHeapReady`
(`ScalarShapedCallRefines` at `members.map Input.declaration`). A member claim need not come
from the shaped route. The declaration of `input` need not be one of the members.
-/
theorem scalarMemberTailCallRefines_of_memberClaims (input : Input)
    (inline : input.inlineClosure = true)
    {members : List Input} (nodup : (members.map (·.declaration.name)).Nodup)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    (memberRefines :
      ∀ member ∈ members, ∃ body, member.declaration.value = .code body ∧
        MemberCallRefines (fun _ _ _ => True) (input.headerProgram inline)
          (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
          Source.Model.prims (signature.locals member.declaration.name)
          (memberClaims member.declaration.name) (members.map Input.declaration) member.function
          member.declaration body)
    {shapes : ShapeContext} {claims : ClaimContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members)) (index : Nat)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    (checked :
      module.checkMemberTail
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) callee index signature shapes claims memberClaims
          input.code = true) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      (members.map Input.declaration) input.function input.declaration input.code := by
  have ready := BodyModule.checkMemberTail_sound (certified := input.programCertificate)
    (counted := false)
    (functions := fun _ => none) (base := Source.Model.prims) (post := fun _ _ _ => True) rfl
    (fun _ _ found _ _ _ _ primitive => by
      rw [moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive)] at found
      cases found)
    (fun name function found d declarationMem named => by
      obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
      subst named
      rw [moduleFunctions_of_mem nodup memberMem] at found
      cases found
      exact memberRefines member memberMem)
    input.code checked
  rw [← code_eq] at ready
  have claim := ScalarShapedReady.scalarShapedCallRefines callee rfl baseContext_eq ready
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/--
**The member claim of a body with scalar and `size_t` field reads (compiler IR → C refinement).** Let `input`
be an input evaluated with the inline-closure header (`inline`) and `P` a module whose bodies
allocate no object with a scalar area (`scalarFree`) and of which no declaration is a modeled
extern (`notExtern`), and `table` a call table over the lookup of a list `links` of names and
functions linked to the table bodies of their names or of their narrow conversions, or to the
header's conversions of `USize` and `UInt64` (`linked`, `Header.ExternLink`). For every generated
callee with the base context, declaration, body and lowering of the input, every shape context
`shapes`, claim context `claims` and witness `witness` that passes
`BodyModule.validateScalarShaped` for the profile `BodyProfile.header` at the arities of `P`, the
call table `table`, the object-tag layer `ObjectTagLayer.header`, the scalar getters of the
header, the module `P` and no calls (`checked`), whose nodes are those of the contract route
(`lined`) and whose `let` values allocate no object with a scalar area (`free`), the Clight
function of the input refines its body in the model of the closed calls of `P` over the top-half
primitives from and to `ScalarHeapReady` (`MemberCallRefines ScalarHeapReady`, by
`BodyModule.memberCallRefines`, whose closed calls refine over the links under every
`ScalarHeapSince` by `Header.closedCallsRefineWith_externLinks` at
`ScalarHeapSince.callsRefineAt_externLinks`). With no links the table is the empty one. The
declaration of `input` need not be one of `P`.
-/
theorem scalarMemberCallRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)} (scalarFree : scalarFreeModule P = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    {shapes : ShapeContext} {claims : ClaimContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ScalarShapedWitness}
    (checked :
      BodyModule.validateScalarShaped false
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls P))
          table
          (some (ObjectTagLayer.header input.programCertificate []
            (input.inlineHeader_build_eq inline) (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          (some ⟨GetterMembers.ofProgram input.programCertificate []
            (input.inlineHeader_build_eq inline)⟩)
          shapes claims P none none none callee witness input.code = true)
    {excluded : List Name} {lineChecked : List (Decl .impure)}
    (lined : witness.contractLine excluded lineChecked input.code = true)
    (free : letsAll (fun declaration => scalarFreeValue declaration.value) input.code = true) :
    MemberCallRefines ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims P
      input.function input.declaration input.code := by
  rw [← code_eq] at checked lined free
  obtain ⟨header⟩ := input.headerCertificates.2
  have claim := BodyModule.memberCallRefines (certified := input.programCertificate)
    (base := Source.Model.prims) rfl baseContext_eq
    (Source.Model.closeCalls_keepsScalarFree scalarFree)
    (fun heap => Header.closedCallsRefineWith_externLinks
      (run := fun _ => ClightCallRunAt (ScalarHeapSince heap) (input.headerProgram inline)
        (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection)
      linked notExtern
      (ScalarHeapSince.callsRefineAt_externLinks input.programCertificate
        (input.headerProgram inline) rfl header (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection linked notExtern heap))
    (fun d member _ function mapped => by
      obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
      exact absurd (Header.ExternLink.mem_primNames
        (linked (_, function) (List.mem_append_right before List.mem_cons_self)))
        (notExtern d member))
    checked lined (letsAll_sound _ free)
  rw [declaration_eq, code_eq, lowered_eq] at claim
  exact claim

/-- The top-half primitives with the partial applications at the arities of a module of inputs
`members` keep the heap on every call of a name of `readNames callees`, for callees among the
members (`subset`) none of which is named by a modeled extern (`notExtern`): such a call is a call
of a header row, which keeps the state, and no modeled extern answers a callee. -/
theorem readNames_primKeeps {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {callees : List Input} (subset : ∀ callee ∈ callees, callee ∈ members) :
    ∀ name values (state finalState : CertiLean.Runtime.State) result,
      readNames callees name = true →
      (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls (members.map Input.declaration))).call name values state
        finalState result → finalState.heap = state.heap := by
  intro name _ _ _ _ accepted call
  rcases Bool.or_eq_true_iff.mp accepted with row | member
  · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp row
    rw [Source.Model.Prim.state_eq_of_mem_rowNames call (Source.rowOf?_mem found)]
  · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp member
    rw [moduleFunctions_eq_none_of_mem_primNames
      (fun callee mem => notExtern callee (subset callee mem))
      (Source.Model.Prim.mem_primNames call)] at found
    cases found

/--
**The calls of members of a module of inputs.** Let `input` be an input evaluated with the
inline-closure header (`inline`), `members` inputs with distinct declaration names (`nodup`), none
named by a modeled extern (`notExtern`), and `callees` some of them (`subset`). For a shape
signature `signature` that claims no result shape for a modeled extern (`results`) and under which
a flag `counted`, `checkModuleKeeping` accepts the module (`shaped`: the body of every member is
checked, except, when `counted = false`, a member named by `readNames callees` with no result
shape), parameter claims `memberClaims`, bodies of the module that pass `storeFreeBodies (readNames
callees)` when `counted = false` (`stored`), the claims `MemberCallRefinesWith (ScalarCallReady
counted) (scalarMemberPost counted)` of the callees from the parameter shapes and claims of their
names (`memberRefines`) and a call table `module` over `moduleFunctions callees`, these are the
calls of members (`MemberCalls … counted`) of the module `members.map Input.declaration` over the
top-half primitives with the partial applications at its arities, at every claim context `claims`:
its closed calls are shaped (`closedCall_callsShaped_keeping`), no modeled extern answers a callee,
and, at `counted = false`, a closed call of a callee keeps the heap (`Source.closedCall_heap_eq`),
so it keeps every claim on a field path.
-/
def memberCallsOf (input : Input) (inline : input.inlineClosure = true) {members : List Input}
    (nodup : (members.map (·.declaration.name)).Nodup)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {callees : List Input} (subset : ∀ callee ∈ callees, callee ∈ members)
    (signature : ShapeSignature) (memberClaims : Name → ClaimContext)
    (results : ∀ name, name ∈ Source.primNames → signature.result name = none)
    (counted : Bool)
    (shaped : checkModuleKeeping (fun name => !counted && readNames callees name)
      (members.map Input.declaration) signature = true)
    (stored : (counted || storeFreeBodies (readNames callees) (members.map Input.declaration)) = true)
    (memberRefines :
      ∀ callee ∈ callees, ∃ body, callee.declaration.value = .code body ∧
        MemberCallRefinesWith (ScalarCallReady counted) (scalarMemberPost counted)
          (input.headerProgram inline) (input.headerRuntime inline)
          Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims
          (signature.locals callee.declaration.name) (memberClaims callee.declaration.name)
          (members.map Input.declaration) callee.function callee.declaration body)
    (module : BodyModule (input.headerProgram inline) (moduleFunctions callees))
    (claims : ClaimContext) :
    MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
      claims counted where
  signature := signature
  callsShaped :=
    closedCall_callsShaped_keeping (prims_withPartialApply_literalRefinement _)
      (prims_withPartialApply_boxingRefinement _) (CallsShaped.prim results)
      (fun _ _ named _ _ _ _ called below => by
        obtain ⟨plain, accepted⟩ := Bool.and_eq_true_iff.mp named
        have stored : storeFreeBodies (readNames callees) (members.map Input.declaration) = true :=
          by simpa only [show counted = false by simpa using plain, Bool.false_or] using stored
        exact ⟨Source.closedCall_heap_eq (prims_withPartialApply_literalRefinement _)
            (readNames_primKeeps notExtern subset) stored accepted called,
          closeCallsAt_heapBelowNext (globals := GlobalInfo.ofDecls (members.map Input.declaration))
            (P := members.map Input.declaration) called below⟩)
      shaped
  base := Source.Model.prims
  primitives_eq := rfl
  table := moduleFunctions callees
  module := module
  memberClaims := memberClaims
  notPrimitive _ _ found _ _ _ _ primitive := by
    rw [moduleFunctions_eq_none_of_mem_primNames
      (fun callee mem => notExtern callee (subset callee mem))
      (Source.Model.Prim.mem_primNames primitive)] at found
    cases found
  refines name function found d declarationMem named := by
    obtain ⟨callee, calleeMem, rfl, rfl⟩ :=
      moduleFunctions_member nodup subset found declarationMem named
    subst named
    exact memberRefines _ calleeMem
  pathsKept plain name function found _ _ _ _ called _ _ _ _ _ _ _ before := by
    have stored : storeFreeBodies (readNames callees) (members.map Input.declaration) = true := by
      simpa only [plain, Bool.false_or] using stored
    have accepted : readNames callees name = true := by
      simp only [readNames, found, Option.isSome_some, Bool.or_true]
    rw [Source.closedCall_heap_eq (prims_withPartialApply_literalRefinement _)
      (readNames_primKeeps notExtern subset) stored accepted called]
    exact before

end Input

end Closing

end CertiLean.EndToEnd
