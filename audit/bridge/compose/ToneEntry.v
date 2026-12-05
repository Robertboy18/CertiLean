(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Two worked instances of the entry theorem [entry_runs_instance]
    (compose/ShortPath.v): one example each, not all programs.

    Each instance is an imported [e : BridgeGeneralEntry.Entry]
    (compose/ToneEntryStatement.lean) under the imported statement
    [BridgeGeneralEntry.Entry.Runs e], which Lean's kernel proves
    ([toneEntryRuns], [flipLoopEntryRuns]: [Entry.runs_of_at] and
    [Entry.runs_at] at every runtime interface): the input of [e] with the
    entry [int lean_codegen_entry(void) { $3 = callee(arguments); return
    $3; }] appended as [main] translates to a Clight program [cq] (our
    Clight program of the emitted C of the entry program), and for every
    Asm program [tp], with two premises ([lean_forward_simulation
    (Clight.semantics1 cq) (Asm.semantics tp)], the project's simulation
    record, audit/compcert/BackendCertificateSemantics.v, and [determinate
    (Asm.semantics tp)]), [Terminates E0 w] is a behaviour of
    [Asm.semantics tp] and its only behaviour, [w] the word of the result.
    The composite environment and [entry_check] (rocq/EntryCheck.v) at the
    input are proved by evaluation ([lazy]).

    - [tone_entry_runs_asm_behaves_unique]: [toneOf(1)] in the program of
      [tone] and [toneOf] ([BridgeEmitted.toneOfInput]), [w = 20], at the
      statement of the short path, the imported statement
      [BridgeShortPath.ToneEntryRuns] ([Entry.Runs toneEntry] unfolded) and
      the program [toneEntryInput]; [entry_check] admits no external
      function.
    - [flip_loop_entry_runs_asm_behaves_unique]: [flipLoop(1, 7)] in the
      program of [flipLoop] (a self tail call: on [1] it jumps back to its
      start once), [w = 7], under [Entry.Runs flipLoopEntry]; [entry_check]
      admits every external function.

    The file defines no module alias of the import: its [L] is that of
    ShortPath.v, so [Print Assumptions] names the flags of the import
    under the names of compose/trusted-assumptions.txt. *)
From compcert Require Import Coqlib Errors Integers AST Ctypes Clight Events.
From compcert Require Smallstep Behaviors Asm.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Program Bridge.Expr Bridge.Memory Bridge.EvalExpr Bridge.BridgeCheck Bridge.ShortPath
  Bridge.EntryCheck.
Require Bridge.BackendCertificateSemantics.

(** * The statement of the short path, from [ToneEntryRuns] *)

(** The word of [toneEntry] is [20]. *)
Lemma tone_entry_word : uint32_of_lean (L.BridgeGeneralEntry_Entry_word L.BridgeShortPath_toneEntry) = Int.repr 20.
Proof.
  change (uint32_of_lean (L.UInt32_ofNat (Nat.iter 20 Lean.Nat_succ Lean.Nat_zero)) = Int.repr 20).
  rewrite uint32_ofNat_match. reflexivity.
Qed.

(** The theorem of the short path at its statement (premise [Box
    ToneEntryRuns], program [toneEntryInput]): [entry_runs_instance] at
    [toneEntry], whose [Entry.Runs] is [ToneEntryRuns] and whose entry
    program is [toneEntryInput] (by conversion), with [entry_check] at the
    input [toneOfInput], no external function allowed, by [lazy]. *)
Theorem tone_entry_runs_asm_behaves_unique :
  Box L.BridgeShortPath_ToneEntryRuns ->
  exists cp, program_of_lean L.BridgeShortPath_toneEntryInput = OK cp /\
  forall tp,
  Bridge.BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cp) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 20)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 20)).
Proof.
  intros H. rewrite <- tone_entry_word.
  refine (entry_runs_instance L.BridgeShortPath_toneEntry (fun _ _ _ _ => false) _ _ H).
  - Bridge.KeepOpt.composite_env_exists.
  - unfold entry_check. with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

(** * The flipLoop instance, from [Entry.Runs flipLoopEntry] *)

(** [entry_runs_instance] at [flipLoopEntry], with [entry_check] at its
    input, every external function admitted, by [lazy]. *)
Theorem flip_loop_entry_runs_asm_behaves_unique :
  Box (L.BridgeGeneralEntry_Entry_Runs L.BridgeShortPath_flipLoopEntry) ->
  entry_behaves L.BridgeShortPath_flipLoopEntry.
Proof.
  intros H. refine (entry_runs_instance L.BridgeShortPath_flipLoopEntry (fun _ _ _ _ => true) _ _ H).
  - Bridge.KeepOpt.composite_env_exists.
  - unfold entry_check. with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

Check tone_entry_runs_asm_behaves_unique.
Check flip_loop_entry_runs_asm_behaves_unique.
Print Assumptions tone_entry_runs_asm_behaves_unique.
Print Assumptions flip_loop_entry_runs_asm_behaves_unique.
