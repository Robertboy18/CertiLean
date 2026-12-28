/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Thunk

/-!
# Discharging the counted callback premise for a checked thunk

The counted route verifies the forwarding wrapper and its direct callee
independently. Its call run supplies the stopped call required by the
application layer. The proof works with every code map respecting the
actual program's function pointers.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Thunk

/-- A callback executed at the precise arguments produced by an erased
capture and boxed unit, with the state and result proved by `Executes`. -/
def calls (callback : Name) : SourceCalls :=
  fun name args s t v => name = callback ∧ args = arguments ∧ t = s ∧ v = .tagged 0

variable {context : Direct.Context} {codes : Name → Value}
  {outer inner : Closing.Input} {need : RouteConfig} {base : MpzGhost → Runtime.Interface}

/-- The verified function has the identifier of the actual closure block
and precisely the prototype `lean_apply_1` will use for this arity. -/
theorem code
    (pointers : CodePointers outer.program context codes)
    (lookup : outer.evaluation.lowered.definitions.lookup outer.identifier =
      some (.function (.internal outer.function)))
    (checked : Closing.builtCheck context outer.declaration outer.identifier = true)
    (type : ClightSemantics.functionType outer.function =
      ClosureApplicationRuntimeLayer.calleeFunctionType outer.declaration.params.toList.length) :
    Closing.ClosureCode outer.program Runtime.Interface.empty codes outer.declaration outer.function := by
  let target : CallTarget outer.program (Closing.moduleFunctions [outer]) :=
    ⟨outer.declaration.name, outer.identifier, outer.function,
      by simp [Closing.moduleFunctions],
      outer.function_mem lookup, outer.contains.nodup⟩
  exact Closing.ClosureCode.of_check pointers target checked type

/-- At every callback depth, the actual forwarding code returns boxed
unit in the original state. The lower bound on its memory is the same
counted tie required by the wrapper. -/
theorem callbacksAt {asked : List Contract.Entry}
    (verified : HeaderRouteModuleCallRefines need outer.program (members outer inner)
      outer.function outer.declaration outer.code .none false asked)
    (executes : Executes outer inner)
    (target : Closing.ClosureCode outer.program Runtime.Interface.empty
      codes outer.declaration outer.function)
    (closures : need.closures = true)
    (runtime : RouteRuntime outer.program base .none asked) :
    RouteForeignClosures need base outer.program Program.GeneratedMainInlineHeader.identifiers.projection
      codes [] (calls outer.declaration.name) where
  keeps := by
    rintro _ _ state last _ ⟨_, _, same, _⟩
    subst last
    exact ⟨.refl state, fun below => ⟨below, Nat.le_refl _, fun _ _ _ found =>
      ⟨_, found, id⟩⟩⟩
  objects := by
    rintro _ _ _ _ _ ⟨_, _, _, rfl⟩
    trivial
  runs := by
    intro entry heap depth
    induction depth with
    | succ _ ih =>
      exact CalleesRunWith.externalUnion ih (ClosureApplicationRuntimeLayer.Call outer.program _)
    | zero =>
      rintro name values state last result ⟨_, named, args, post, out⟩
      subst name values last result
      obtain ⟨bound, final, assigned, executed, same⟩ := executes.runs state
      have run := verified base runtime codes entry heap arguments state bound (.tagged 0) final
        executes.typed assigned executed
      rw [same] at run
      refine target.stoppedRun executes.typed run (runtime.silent _) (fun allocation s m => ?_)
      constructor
      · rintro ⟨counts, held⟩
        refine ⟨counts, held.closureHeap (by rw [closures]; exact Bool.or_true _), ?_⟩
        intro _ found
        obtain rfl := List.mem_singleton.mp found
        exact held
      · exact fun held => ⟨held.1, held.2.2 _ List.mem_cons_self⟩

/-- The stand-alone implementation selects no additional header contracts. -/
theorem callbacks
    (verified : HeaderRouteModuleCallRefines need outer.program (members outer inner)
      outer.function outer.declaration outer.code)
    (executes : Executes outer inner)
    (target : Closing.ClosureCode outer.program Runtime.Interface.empty
      codes outer.declaration outer.function)
    (closures : need.closures = true)
    (runtime : RouteRuntime outer.program base .none []) :
    RouteForeignClosures need base outer.program Program.GeneratedMainInlineHeader.identifiers.projection
      codes [] (calls outer.declaration.name) :=
  callbacksAt verified executes target closures runtime

end Thunk

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
