/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.Simulation.Concrete.Closure.ApplicationLet

/-!
# The counted claim over closure applications

`EntryCountedRefinesWith … applyClosure` states the counted claim in the model whose closure
applications are `applyClosure`, in `clightModel program (dispatcher program)`, from every caller
with `CountsReady`. A body that applies a closure needs two more things of its claim: a runtime
that declares the `lean_apply_n` it calls, and callers whose memory relates the closure objects of
the source heap to their blocks (`EmbeddedClosureHeapRelation`), as the step of a closure
application (`LocatedEntryRelation.countedClosureApplicationLetRecursive`) asks of its state.

* `EntryClosureCountedRefines program runtime projectionIds function declaration body code
  headroom globals applyClosure`: every terminating run of `body` in that model is a
  `ClosureCountedCallRun` of `function` in `clightModel program runtime` at `code`;
* `EntryCountedRefinesWith.entryClosureCountedRefines`: the counted claim gives it at
  `dispatcher program`, `dispatcherIds` and every `code`, so no present claim weakens.

At `applyClosure := MatchedApplyClosure call` the closure applications of the model are the
matched saturating applications of `lean_apply_n` whose runs call `call`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`EntryClosureCountedRefines program runtime projectionIds function declaration body code headroom
globals applyClosure`: in the model of the top-half primitives with the partial applications at the
arities `globals` and the closure applications `applyClosure`
(`(Source.Model.prims.withPartialApply globals).withApplyClosure applyClosure`), every terminating
run of `body`, entered with arguments of the parameter types of `declaration` bound in the frame
`Source.Model.enter state`, to `result` in `bodyState`, is a `ClosureCountedCallRun` of `function`
in `clightModel program runtime`, at the projection identifiers `projectionIds`, the code map
`code` and `headroom`, from the arguments of the parameters that are not void
(`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`, which
has the generated type of the result type of `declaration`. Compiler IR → C refinement.
-/
def EntryClosureCountedRefines (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value) (headroom : Nat)
    (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withPartialApply globals).withApplyClosure applyClosure))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withPartialApply globals).withApplyClosure applyClosure))
        .empty entryState body (.returned result bodyState) →
    ClosureCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) code headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **No present claim weakens.** The counted claim `EntryCountedRefinesWith` gives
`EntryClosureCountedRefines` at `dispatcher program`, `dispatcherIds` and every code map
(`EntryCountedCallRun.closureCountedCallRun`). -/
theorem EntryCountedRefinesWith.entryClosureCountedRefines {program : CheckedProgram}
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    {headroom : Nat} {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (claim :
      EntryCountedRefinesWith program function declaration body headroom globals applyClosure)
    (code : Name → Value) :
    EntryClosureCountedRefines program (dispatcher program) dispatcherIds function declaration body
      code headroom globals applyClosure :=
  fun arguments state entryState result bodyState typed bound execution =>
    (claim arguments state entryState result bodyState typed bound execution).closureCountedCallRun
      code

end CertiLean.EndToEnd
