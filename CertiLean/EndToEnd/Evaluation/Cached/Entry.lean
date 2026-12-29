/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Program.Ground.Represents

/-! # Recovering a source function from a static closure

A static object and a getter can supply the same closure graph. Check
the function's name, C symbol and arity against the function table of
the very certificate that produced the program. The graph describes
the function value. Invoking it requires a separate body proof.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached
open CertiLean.CompCert.V318 Concrete.Global CertiLean.EmitC ToClight

universe u v

/-- The compiler's global has this value in the initial C memory. -/
def StaticHolds (p : Clight.ProgramInput) (key : String) (graph : GroundValue) : Prop :=
  ∃ m, initialMemory p = some m ∧ ∃ block word,
    (ofProgram p).findSymbol (LP64ClightContext.sourceIdentifier key) = some block ∧
    m.load .int64 block 0 = some word ∧ GroundRepresents m (ofProgram p) word graph

variable {A : Sort u} {B : Sort v} {mod : Lean.Name} {decls : Array Lean.Name}
  {out : String} {resolved : Resolve.FunctionSection} {rt : Resolve.RuntimeBoundary}
  {ctx : ToClight.Context} {hdr : Program.HeaderBoundary} {main : Clight.Ident}

/-- The recovered closure has an erased prefix. A single data projection
may recover the source function from a structure only if it determines
the entire result. The observation is either placement or an actual load. -/
def Entry (_cert : Program.Certificate mod decls out resolved rt ctx hdr main)
    (read : GroundValue → Prop) (entry : Lean.Name) (symbol : String) (arity erased : Nat)
    (target : B) (view : A → B) (result : A) : Prop :=
  read (.closure symbol arity (List.replicate erased (.boxed 0))) ∧
  (resolved.functions.lookup entry).map (fun fn => (fn.cName, fn.signature.params.size)) =
    some (symbol, arity) ∧ erased < arity ∧
  Function.Injective view ∧ ∀ y, target = view y ↔ y = result

/-- Identify the closure from the concrete read, the resolved function
and the source equation. No premise about executing the target is used. -/
theorem entry (cert : Program.Certificate mod decls out resolved rt ctx hdr main)
    (read : GroundValue → Prop) (entry : Lean.Name) (symbol : String) (arity erased : Nat)
    (loaded : read (.closure symbol arity (List.replicate erased (.boxed 0))))
    (target : B) (view : A → B) (inj : Function.Injective view) (result : A)
    (binding : (resolved.functions.lookup entry).map
      (fun fn => (fn.cName, fn.signature.params.size)) = some (symbol, arity))
    (partialArgs : erased < arity)
    (source : target = view result) :
    Entry cert read entry symbol arity erased target view result := by
  refine ⟨loaded, binding, partialArgs, inj, ?_⟩
  intro y
  rw [source, inj.eq_iff, eq_comm]

end CertiLean.EndToEnd.Cached
