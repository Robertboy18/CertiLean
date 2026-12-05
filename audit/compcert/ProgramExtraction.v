(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The extraction settings of the program of a run file (the extracted driver).

   audit/compcert/binary.sh appends to this file `Require <Module>.` and
   `Separate Extraction <Module>.<program>.`, where <Module>.<program> is the
   program of the run's Clight and Asm theorems: LeanCodegenRun.leancodegen_run_program
   (the run file that `lake exe certify --compcert` writes), the
   `wrap_run_main` of the exported program. Separate Extraction writes one
   OCaml module per Rocq module that defines a part of the program (the
   program file, LeanRuntimeContracts and the run file) and one per Stdlib or
   CompCert module it uses. binary.sh keeps the first ones, compiles them
   against the OCaml modules of the CompCert 3.18 tree (whose extraction/
   directory holds CompCert's own extraction of Compiler.transf_clight_program
   and the modules it uses) and links them with audit/compcert/AsmDriver.ml.

   The mappings are those of CompCert 3.18's extraction/extraction.v and
   x86/extractionMachdep.v (without the three of the parser's Cabs module,
   which the program does not use), so that every type the program uses is
   extracted as in the CompCert tree. *)

From Stdlib Require DecidableClass.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNativeString.
From compcert Require Coqlib Wfsimpl Decidableplus Iteration.
From compcert Require Selection RTLgen Inlining Allocation Linearize SimplExpr SelectOp.
From compcert Require Memory Compopts Compiler.

Extraction Language OCaml.
Extract Inlined Constant Coqlib.proj_sumbool => "(fun x -> x)".
Extract Inlined Constant Datatypes.fst => "fst".
Extract Inlined Constant Datatypes.snd => "snd".

Extraction Inline DecidableClass.Decidable_witness DecidableClass.decide
  Decidableplus.Decidable_and Decidableplus.Decidable_or
  Decidableplus.Decidable_not Decidableplus.Decidable_implies.

Extraction Inline Wfsimpl.Fix Wfsimpl.Fixm.
Extraction Inline Errors.bind Errors.bind2.
Extraction NoInline Memory.Mem.valid_pointer.

Extract Constant Iteration.GenIter.iterate =>
  "let rec iter f a =
     match f a with Coq_inl b -> Some b | Coq_inr a' -> iter f a'
   in iter".

Extract Constant Selection.compile_switch =>
  "Switchaux.compile_switch".
Extract Constant Selection.if_conversion_heuristic =>
  "Selectionaux.if_conversion_heuristic".
Extract Constant RTLgen.more_likely =>
  "RTLgenaux.more_likely".
Extraction Inline RTLgen.ret RTLgen.error RTLgen.bind RTLgen.bind2.

Extract Inlined Constant Inlining.should_inline =>
  "Inliningaux.should_inline".
Extract Inlined Constant Inlining.inlining_info =>
  "Inliningaux.inlining_info".
Extract Inlined Constant Inlining.inlining_analysis =>
  "Inliningaux.inlining_analysis".
Extraction Inline Inlining.ret Inlining.bind.

Extract Constant Allocation.regalloc => "Regalloc.regalloc".
Extract Constant Linearize.enumerate_aux =>
  "Linearizeaux.enumerate_aux".
Extract Constant SimplExpr.first_unused_ident =>
  "Camlcoq.first_unused_ident".
Extraction Inline SimplExpr.ret SimplExpr.error SimplExpr.bind
  SimplExpr.bind2.

Extract Constant Compopts.optim_for_size =>
  "fun _ -> !Clflags.option_Osize".
Extract Constant Compopts.va_strict => "fun _ -> false".
Extract Constant Compopts.propagate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 1".
Extract Constant Compopts.generate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 2".
Extract Constant Compopts.optim_tailcalls =>
  "fun _ -> !Clflags.option_ftailcalls".
Extract Constant Compopts.optim_constprop =>
  "fun _ -> !Clflags.option_fconstprop".
Extract Constant Compopts.optim_CSE =>
  "fun _ -> !Clflags.option_fcse".
Extract Constant Compopts.optim_redundancy =>
  "fun _ -> !Clflags.option_fredundancy".
Extract Constant Compopts.thumb =>
  "fun _ -> !Clflags.option_mthumb".
Extract Constant Compopts.debug =>
  "fun _ -> !Clflags.option_g".

Extract Constant Compiler.print_Clight => "PrintClight.print_if".
Extract Constant Compiler.print_Cminor => "PrintCminor.print_if".
Extract Constant Compiler.print_RTL => "PrintRTL.print_if".
Extract Constant Compiler.print_LTL => "PrintLTL.print_if".
Extract Constant Compiler.print_Mach => "PrintMach.print_if".
Extract Constant Compiler.print =>
  "fun (f: 'a -> unit) (x: 'a) -> f x; x".
Extract Constant Compiler.time => "Timing.time_coq".

Extract Constant Archi.win64 =>
  "match Configuration.system with
    | ""cygwin"" when ptr64 -> true
    | _ -> false".
Extract Constant SelectOp.symbol_is_relocatable =>
  "match Configuration.system with
    | ""macos"" -> C2C.atom_is_external
    | ""cygwin"" ->
        if Archi.ptr64 then C2C.atom_is_external else (fun _ -> false)
    | _ -> C2C.atom_needs_GOT_access".

Extraction Blacklist List String Int.
Set Extraction AccessOpaque.

Set Extraction Output Directory "../extraction".
