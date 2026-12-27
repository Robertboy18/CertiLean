/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.Simulation.Concrete.SelfTail.Framed

/-!
# A self tail recursive declaration of a module from its body certificate

`ModuleCallee.ofReady` makes a declaration with a body certificate at `tails = false`
(`CalleeBodyReady`) a declaration of its module. `ModuleCallee.ofSelfTail` does the same for a
body certified at `tails = true`, whose self tail calls jump back to `_start`
(`BodyReadyWith.selfTail`): the framed simulation of the body
(`CalleeBodyReadyWith.framedLocatedRecursive`) takes the framed restarts of the self tail calls,
which `SelfTailCallee.moduleCallee` gives by induction on the closed calls of the module.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/--
Calls refine from the arguments that the C functions take (`CallsRefineEntries`) if their calls
of the name of the self tail recursive declaration `f` refine so (`own`) and their other calls, as
calls of a larger relation `others` (`contained`), refine so (`rest`): `CallsRefine.ofSplit` at
`EntriesRun`.
-/
theorem CallsRefineEntries.ofSplit {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} (f : SelfTailCallee program runtime)
    {calls others :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (contained : ∀ name arguments state finalState result,
      calls name arguments state finalState result → others name arguments state finalState result)
    (own : CallsRefineEntries program runtime projectionIds P functions
      (SelfTailCallee.callsOf f.callee.declaration.name calls))
    (rest : CallsRefineEntries program runtime projectionIds P functions
      (SelfTailCallee.callsExcept f.callee.declaration.name others)) :
    CallsRefineEntries program runtime projectionIds P functions calls :=
  CallsRefine.ofSplit own fun _ _ _ _ _ call =>
    rest _ _ _ _ _ ⟨call.1, call.2.1, contained _ _ _ _ _ call.2.2⟩

/--
**A self tail recursive declaration as a declaration of its module, from its body certificate.**
Let `f` be a generated function in the checked program `program` assembled from `certified`
(`checkedProgramInput`), emitted in the context of the function section `resolved`
(`baseContext_eq`), whose name `functions` maps to its lowered function (`functionLookup`), in a
module `P` in which its declaration is the only one with its name (`unique`), over primitives that
make no call of that name (`primitiveCalls`), and let the closed calls of `P` of the other names
refine both from all the arguments and from the arguments that the C functions take (`others`,
`BothRun`). If the body of `f` is certified at `tails = true` with no ground read and no once
cell (`CalleeBodyReadyWith … false [] [] true`), `f` is a `ModuleCallee`: the framed simulation
of the body (`CalleeBodyReadyWith.framedLocatedRecursive`) at the declaration's result type
(`JoinedCallee.returnTypesReady`) under the framed restarts of its self tail calls
(`SelfTailCallee.moduleCallee`), whose calls of the name of `f` refine by the induction and the
others by `others` (`CallsRefine.ofSplit`, `CallsRefineEntries.ofSplit`).
-/
def ModuleCallee.ofSelfTail
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions f.callee.declaration.name = some f.callee.lowered.function)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ primitives.call f.callee.declaration.name arguments state finalState result)
    (others : CallsRefineWith (BothRun (ClightCallRun program runtime projectionIds) P) P functions
      (SelfTailCallee.callsExcept f.callee.declaration.name
        fun name arguments state finalState result =>
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result))
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions f.callee
        false [] [] true false f.callee.code) :
    ModuleCallee program runtime projectionIds P primitives functions f.callee.declaration :=
  f.moduleCallee
    (fun closed own restarts =>
      ready.framedLocatedRecursive checkedProgramInput baseContext_eq closed
        (CallsRefine.warm _ (CallsRefine.ofSplit (own.imp fun _ _ _ _ _ _ _ ran => ran.1)
          (CallsRefine.mono
            (others.imp (run' := fun _ => ClightCallRun program runtime projectionIds)
              fun _ _ _ _ _ _ _ ran => ran.1)
            fun _ _ _ _ _ call => ⟨call.1, closed _ _ _ _ _ call.2⟩)))
        (fun _ _ => (CallsRefineEntries.ofSplit f closed
          (own.imp fun _ _ _ _ _ _ _ ran => ran.2)
          (others.imp fun _ _ _ _ _ _ _ ran => ran.2)).warm _)
        f.callee.returnTypesReady (staticValue := fun _ => .tagged 0)
        (StaticValues.placed_nil _ _ _ _ _) (fun _ member => nomatch member)
        (value := fun _ => .tagged 0) (fun _ member => nomatch member)
        (fun member => nomatch member) (fun _ member => nomatch member) (fun _ => restarts)
        (.true _ _ _))
    primitiveCalls unique functionLookup

end CertiLean.CompCert.V318.Concrete.Runtime
