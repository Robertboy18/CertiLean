/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Evaluation.Certificates
public meta import CertiLean.Program.Header.OriginalImmediate
public meta import CertiLean.Runtime.Header.Clight1
public meta import CertiLean.Runtime.Header.Main

public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.CompCert.V318.IdentifierNodup
public import CertiLean.EndToEnd.Evaluation.Certificates
public import CertiLean.Program.Header.OriginalImmediate
public import CertiLean.Runtime.Header.Main

/-!
# The fixed choices of a certified program

A `Config` fixes what an end-to-end theorem depends on besides the recorded
compiler run: the Clight lowering context, the stage of the `lean.h` slice
linked with the generated code, the imported initializers the header declares,
and CompCert's `main` identifier. `Config.Facts` collects every fact about
these choices that does not depend on the declaration: the header and the
CompCert helper declarations as values with their equations, the
duplicate-free names of these prelude definitions, and the checked composite
environment of the header. They are proved once, in `Config.lp64Facts` and
`Config.lp64InlineClosureFacts`, and every program evaluated under
`Config.lp64` or `Config.lp64InlineClosure` (see `EndToEnd.Evaluation`) reuses
them instead of having the kernel recompute them.
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318 CertiLean.EndToEnd

/-- Check the composite layout on the header; successful assembly preserves its composite types. -/
def Certificate.withCheckedLayout
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : HeaderBoundary} {main : Clight.Ident}
    (certificate : Certificate moduleName declarationNames output resolved runtime context header main)
    (layout : (Concrete.buildCompositeEnvironment header.compositeTypes).isOk = true) :
    Concrete.CheckedProgram where
  input := certificate.program
  composites := okValue _ layout
  compositeCheck := by
    rw [certificate.compositeTypes_eq]
    exact eq_okValue _ layout

end CertiLean.EmitC.Program

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The reconstructions of the pinned `lean.h` slice that generated code can be linked with. -/
inductive HeaderStage where
  /--
  The Clight2 header of `RuntimeHeaderClight.build`, as exported after
  CompCert's `SimplLocals`.
  -/
  | clight2
  /--
  The Clight1 header of `Clight1.RuntimeHeader.build`, one pass earlier, whose internal helpers
  read their parameters from memory.
  -/
  | clight1
  /--
  The Clight1 header of `GeneratedMain.InlineRuntimeHeaderClight.build`, which also defines the
  helpers of the generated-main inline dependency closure, including `lean_unbox`, `lean_ptr_tag`,
  `lean_obj_tag`, `lean_ctor_get` and `lean_unbox_uint32`. Its scalar test is external.
  -/
  | inlineClosure
  /-- The Clight1 header with the original internal scalar test, tag helpers and decrement. -/
  | originalImmediate

/-- The header boundary of a stage for a lowering context and imported initializers. -/
def HeaderStage.build : HeaderStage → ToClight.Context → List String →
    ToClight.Result Program.HeaderBoundary
  | .clight2 => RuntimeHeaderClight.build
  | .clight1 => Clight1.RuntimeHeader.build
  | .inlineClosure => GeneratedMain.InlineRuntimeHeaderClight.build
  | .originalImmediate => OriginalImmediateHeader.build

/--
The fixed choices of a certified program: the Clight lowering context (on the
LP64 target, the target of the recorded runtime boundary), the header stage,
the imported initialization functions the header declares, and the identifier
of CompCert's `main`.
-/
structure Config where
  context : ToClight.Context
  target_eq : context.target = .lp64
  stage : HeaderStage
  importedInitializers : List String
  main : Clight.Ident

/--
The pinned LP64 configuration: `LP64ClightContext.context`, the Clight1 header
stage, an empty list of imported initializers (the header declares none), and
`main` named by its source identifier. The generated initialization section
keeps the declarations of imported initializers out of the executable unit, so
a module whose initializer calls them needs a configuration whose header
declares them, such as `EndToEnd.ExitSeven.config`.
-/
def Config.lp64 : Config where
  context := LP64ClightContext.context
  target_eq := rfl
  stage := .clight1
  importedInitializers := []
  main := LP64ClightContext.sourceIdentifier "main"

/--
The LP64 configuration with the inline-closure header stage: `Config.lp64` with the header of
`GeneratedMain.InlineRuntimeHeaderClight.build`.
-/
def Config.lp64InlineClosure : Config :=
  { Config.lp64 with stage := .inlineClosure }

/-- Link the original immediate helpers and the initializers declared by the recorded section. -/
def Config.lp64OriginalImmediate (initializers : List String) : Config :=
  { Config.lp64 with stage := .originalImmediate, importedInitializers := initializers }

/--
The LP64 configuration with the inline-closure header stage when `inlineClosure` holds and the
Clight1 stage otherwise: `Config.lp64` with that stage. Its context and `main` are those of
`Config.lp64` for every `inlineClosure`.
-/
def Config.lp64With (inlineClosure : Bool) : Config :=
  { Config.lp64 with stage := bif inlineClosure then .inlineClosure else .clight1 }

/-- The header boundary of `cfg`. -/
def Config.header (cfg : Config) : ToClight.Result Program.HeaderBoundary :=
  cfg.stage.build cfg.context cfg.importedInitializers

/--
The facts about a configuration that every evaluated program under it uses:
the header and the CompCert helper declarations with their equations, the
duplicate-free names of the prelude (helpers, then header definitions), and
the composite environment checked from the header's composite types.
-/
structure Config.Facts (cfg : Config) where
  header : Program.HeaderBoundary
  header_eq : cfg.header = .ok header
  helpers : List (Clight.Ident × Clight.GlobDef)
  helpers_eq : Program.helperDefinitions cfg.context = .ok helpers
  prelude_nodup : ((helpers ++ header.definitions).map Prod.fst).Nodup
  composites : Concrete.CompositeEnvironment
  composites_eq : Concrete.buildCompositeEnvironment header.compositeTypes = .ok composites

kernel_eval lp64Header : Program.HeaderBoundary := Config.lp64.header

kernel_eval lp64Helpers : List (Clight.Ident × Clight.GlobDef) :=
  Program.helperDefinitions Config.lp64.context

/-- The CompCert helpers and the LP64 header define distinct names. -/
theorem lp64Prelude_nodup :
    ((lp64Helpers ++ lp64Header.definitions).map Prod.fst).Nodup := by
  identifiers_nodup

/-- The composite environment of the LP64 header. -/
noncomputable def lp64Composites : Concrete.CompositeEnvironment :=
  okValue (Concrete.buildCompositeEnvironment lp64Header.compositeTypes)
    (by decide +kernel)

/-- The facts of `Config.lp64`, each computed once by the kernel. -/
noncomputable def Config.lp64Facts : Config.lp64.Facts where
  header := lp64Header
  header_eq := lp64Header_eq
  helpers := lp64Helpers
  helpers_eq := lp64Helpers_eq
  prelude_nodup := lp64Prelude_nodup
  composites := lp64Composites
  composites_eq := eq_okValue _ _

kernel_eval lp64InlineClosureHeader : Program.HeaderBoundary := Config.lp64InlineClosure.header

/-- The CompCert helpers and the LP64 inline-closure header define distinct names. -/
theorem lp64InlineClosurePrelude_nodup :
    ((lp64Helpers ++ lp64InlineClosureHeader.definitions).map Prod.fst).Nodup := by
  identifiers_nodup

/-- The composite environment of the LP64 inline-closure header. -/
noncomputable def lp64InlineClosureComposites : Concrete.CompositeEnvironment :=
  okValue (Concrete.buildCompositeEnvironment lp64InlineClosureHeader.compositeTypes)
    (by decide +kernel)

/-- The facts of `Config.lp64InlineClosure`, each computed once by the kernel. -/
noncomputable def Config.lp64InlineClosureFacts : Config.lp64InlineClosure.Facts where
  header := lp64InlineClosureHeader
  header_eq := lp64InlineClosureHeader_eq
  helpers := lp64Helpers
  helpers_eq := lp64Helpers_eq
  prelude_nodup := lp64InlineClosurePrelude_nodup
  composites := lp64InlineClosureComposites
  composites_eq := eq_okValue _ _

/--
The facts of `Config.lp64With inlineClosure`: `Config.lp64Facts` for `false` and
`Config.lp64InlineClosureFacts` for `true`.
-/
noncomputable def Config.lp64WithFacts :
    (inlineClosure : Bool) → (Config.lp64With inlineClosure).Facts
  | false => Config.lp64Facts
  | true => Config.lp64InlineClosureFacts

end CertiLean.EndToEnd
