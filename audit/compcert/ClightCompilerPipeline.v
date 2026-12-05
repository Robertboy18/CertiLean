(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
From Coq Require Import ZArith.
From Coq Require Import List.
From Coq Require Import String.
From Coq Require Import Program.Equality.
Require Import Iteration.
Require Import Errors Clight Asm Compiler.
Require Import BackendCertificateSemantics.
Require Import LeanClightRepresentation.
Require Import CompilerConfigurationSemantics.
Require Import ExternalPreludeSemantics.
Require Import PostorderSemantics.
Require Import BoundedIterationSemantics.

Import ListNotations.
Local Open Scope string_scope.

Definition leancodegen_program_input : LeanClight.program_input :=
  (LeanClight.make_program_input nil (cons (pair LeanClight.positive_one (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true false false true true false false) (String.String (Ascii.Ascii false true false false true true false false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_pointer nil) LeanClight.external_int (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_pointer LeanClight.ctype_void (LeanClight.make_attr false None)) nil) (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 LeanClight.positive_one) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_pointer nil) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_pointer LeanClight.ctype_void (LeanClight.make_attr false None)) nil) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 LeanClight.positive_one) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) String.EmptyString))))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_pointer nil) LeanClight.external_float (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_pointer LeanClight.ctype_void (LeanClight.make_attr false None)) nil) (LeanClight.ctype_float LeanClight.floatsize_f64 (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true false true false false true true false) String.EmptyString))))))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_pointer (cons LeanClight.external_long nil)) LeanClight.external_pointer (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_pointer LeanClight.ctype_void (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_pointer LeanClight.ctype_void (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one)) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_float nil) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_float LeanClight.floatsize_f64 (LeanClight.make_attr false None)) nil) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one)) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_float nil) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_float LeanClight.floatsize_f64 (LeanClight.make_attr false None)) nil) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one)) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long nil) LeanClight.external_float (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) nil) (LeanClight.ctype_float LeanClight.floatsize_f64 (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long nil) LeanClight.external_float (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil) (LeanClight.ctype_float LeanClight.floatsize_f64 (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long nil) LeanClight.external_single (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) nil) (LeanClight.ctype_float LeanClight.floatsize_f32 (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long nil) LeanClight.external_single (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil) (LeanClight.ctype_float LeanClight.floatsize_f32 (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) String.EmptyString))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii false false true true false true true false) String.EmptyString)))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_int nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (cons (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii false true false false true true true false) String.EmptyString)))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_int nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (cons (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false true false false true true true false) String.EmptyString)))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_int nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (cons (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false false true false true true false) String.EmptyString)))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (LeanClight.globdef_function (LeanClight.fundef_external (LeanClight.external_function_runtime (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true false true true false false) (String.String (Ascii.Ascii false false true false true true false false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false false true false true true false) String.EmptyString)))))))))))))))))))) (LeanClight.make_signature (cons LeanClight.external_long (cons LeanClight.external_long nil)) LeanClight.external_long (LeanClight.make_calling_convention None false false))) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (cons (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) nil)) (LeanClight.ctype_long LeanClight.unsigned (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false)))) (cons (pair (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one)))) (LeanClight.globdef_function (LeanClight.fundef_internal (LeanClight.make_function (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed (LeanClight.make_attr false None)) (LeanClight.make_calling_convention None false false) nil nil nil (LeanClight.statement_return (Some (LeanClight.expr_const_int (0%Z) (LeanClight.ctype_int LeanClight.intsize_i32 LeanClight.signed (LeanClight.make_attr false None))))))))) nil)))))))))))))))))))) (cons LeanClight.positive_one (cons (LeanClight.positive_bit0 LeanClight.positive_one) (cons (LeanClight.positive_bit1 LeanClight.positive_one) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one)) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one)) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one)) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit1 LeanClight.positive_one))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit1 LeanClight.positive_one))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (cons (LeanClight.positive_bit1 (LeanClight.positive_bit1 (LeanClight.positive_bit0 (LeanClight.positive_bit0 LeanClight.positive_one)))) (cons (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one)))) nil)))))))))))))))))))) (LeanClight.positive_bit0 (LeanClight.positive_bit0 (LeanClight.positive_bit1 (LeanClight.positive_bit0 LeanClight.positive_one))))).

Definition leancodegen_make_program_result :=
  LeanClight.make_program leancodegen_program_input.

Example leancodegen_make_program_succeeds :
  exists program,
    LeanClight.make_program leancodegen_program_input = OK program.
Proof.
  vm_compute.
  eauto.
Qed.

Example leancodegen_backend_certificate_from_compile :
  forall program assembly,
    LeanClight.make_program leancodegen_program_input = OK program ->
    Compiler.transf_clight_program program = OK assembly ->
    lean_forward_simulation
      (Clight.semantics1 program)
      (Asm.semantics assembly).
Proof.
  intros program assembly Hmake Hcompile.
  exact
    (LeanClight.make_program_backend_certificate
      leancodegen_program_input program assembly Hmake Hcompile).
Qed.

Example leancodegen_backend_preserves_termination :
  forall program assembly trace result,
    LeanClight.make_program leancodegen_program_input = OK program ->
    Compiler.transf_clight_program program = OK assembly ->
    lean_terminates (Clight.semantics1 program) trace result ->
    lean_terminates (Asm.semantics assembly) trace result.
Proof.
  intros program assembly trace result Hmake Hcompile Htermination.
  exact
    (LeanClight.make_program_backend_preserves_termination
      leancodegen_program_input program assembly trace result
      Hmake Hcompile Htermination).
Qed.

Definition leancodegen_source :
  { program : Clight.program |
    LeanClight.make_program leancodegen_program_input = OK program }.
Proof.
  vm_compute.
  eexists.
  reflexivity.
Defined.

Definition leancodegen_source_program : Clight.program :=
  proj1_sig leancodegen_source.

Definition leancodegen_after_simpl_locals
    (configuration : lean_default_compiler_configuration) :
    { program : Clight.program |
      SimplLocals.transf_program leancodegen_source_program = OK program }.
Proof.
  unfold SimplLocals.transf_program.
  cbn.
  repeat rewrite (lean_debug configuration).
  eexists.
  reflexivity.
Defined.

Definition leancodegen_after_cshmgen :
    { program : Csharpminor.program |
      Cshmgen.transl_program leancodegen_source_program = OK program }.
Proof.
  lazy.
  eexists.
  reflexivity.
Defined.

Definition leancodegen_after_cminorgen :
    { program : Cminor.program |
      Cminorgen.transl_program (proj1_sig leancodegen_after_cshmgen) =
        OK program }.
Proof.
  vm_compute.
  eexists.
  reflexivity.
Defined.

Local Transparent AST.typ_eq AST.xtype_eq AST.calling_convention_eq
  AST.signature_eq.

Lemma leancodegen_cminor_solve_empty :
    Cminortyping.S.solve
        {| Cminortyping.S.te_typ := Maps.PTree.Empty;
           Cminortyping.S.te_equ := nil |} =
      OK
        (Cminortyping.S.makeassign
          {| Cminortyping.S.te_typ := Maps.PTree.Empty;
             Cminortyping.S.te_equ := nil |}).
Proof.
  unfold Cminortyping.S.solve.
  rewrite Cminortyping.S.solve_constraints_equation.
  reflexivity.
Qed.

Definition leancodegen_selected_main : CminorSel.function :=
  {|
    CminorSel.fn_sig :=
      {|
        AST.sig_args := nil;
        AST.sig_res := AST.Xint;
        AST.sig_cc :=
          {|
            AST.cc_vararg := None;
            AST.cc_unproto := false;
            AST.cc_structret := false
          |}
      |};
    CminorSel.fn_params := nil;
    CminorSel.fn_vars := nil;
    CminorSel.fn_stackspace := 0;
    CminorSel.fn_body :=
      CminorSel.Sreturn
        (Some
          (CminorSel.Eop
            (Op.Ointconst Integers.Int.zero)
            CminorSel.Enil))
  |}.

Definition leancodegen_select_fundef
    (definition : AST.fundef Cminor.function) :
    AST.fundef CminorSel.function :=
  match definition with
  | AST.Internal _ => AST.Internal leancodegen_selected_main
  | AST.External external => AST.External external
  end.

Definition leancodegen_selected_program : CminorSel.program :=
  AST.transform_program leancodegen_select_fundef
    (proj1_sig leancodegen_after_cminorgen).

Lemma leancodegen_selection_eq :
    Selection.sel_program (proj1_sig leancodegen_after_cminorgen) =
      OK leancodegen_selected_program.
Proof.
  cbv -[Cminortyping.S.solve].
  unfold Cminortyping.S.solve at 1.
  rewrite Cminortyping.S.solve_constraints_equation.
  cbv -[Cminortyping.S.solve].
  reflexivity.
Qed.

Definition leancodegen_after_selection :
    { program : CminorSel.program |
      Selection.sel_program (proj1_sig leancodegen_after_cminorgen) =
        OK program } :=
  exist _ leancodegen_selected_program leancodegen_selection_eq.

Definition leancodegen_rtl_code : RTL.code :=
  Maps.PTree.set 2%positive
    (RTL.Iop
      (Op.Ointconst Integers.Int.zero)
      nil
      1%positive
      1%positive)
    (Maps.PTree.set 1%positive
      (RTL.Ireturn (Some 1%positive))
      (Maps.PTree.empty RTL.instruction)).

Definition leancodegen_rtl_main : RTL.function :=
  {|
    RTL.fn_sig := CminorSel.fn_sig leancodegen_selected_main;
    RTL.fn_params := nil;
    RTL.fn_stacksize := 0;
    RTL.fn_code := leancodegen_rtl_code;
    RTL.fn_entrypoint := 2%positive
  |}.

Definition leancodegen_rtl_fundef
    (definition : AST.fundef CminorSel.function) :
    AST.fundef RTL.function :=
  match definition with
  | AST.Internal _ => AST.Internal leancodegen_rtl_main
  | AST.External external => AST.External external
  end.

Definition leancodegen_rtl_program : RTL.program :=
  AST.transform_program leancodegen_rtl_fundef leancodegen_selected_program.

Lemma leancodegen_rtlgen_eq :
    RTLgen.transl_program leancodegen_selected_program =
      OK leancodegen_rtl_program.
Proof.
  cbv -[RTLgen.transl_fun].
  match goal with
  | |- context [RTLgen.transl_fun ?function ?state] =>
      destruct (RTLgen.transl_fun function state) eqn:Htranslation
  end.
  - vm_compute in Htranslation.
    discriminate.
  - destruct p as [entry parameters].
    destruct s' as [nextreg nextnode code wellformed].
    cbv in Htranslation.
    dependent destruction Htranslation.
    reflexivity.
Qed.

Definition leancodegen_after_rtlgen :
    { program : RTL.program |
      RTLgen.transl_program (proj1_sig leancodegen_after_selection) =
        OK program } :=
  exist _ leancodegen_rtl_program leancodegen_rtlgen_eq.

Fixpoint rtl_external_prelude
    (definitions : list
      (AST.ident * AST.globdef (AST.fundef RTL.function) unit)) :
    list (AST.ident * AST.external_function) :=
  match definitions with
  | nil => nil
  | (identifier, AST.Gfun (AST.External external)) :: rest =>
      (identifier, external) :: rtl_external_prelude rest
  | _ :: rest => rtl_external_prelude rest
  end.

Definition leancodegen_external_prelude :
    list (AST.ident * AST.external_function) :=
  rtl_external_prelude
    (List.firstn 19 (AST.prog_defs leancodegen_rtl_program)).

Definition leancodegen_public_identifiers : list AST.ident :=
  AST.prog_public leancodegen_rtl_program.

Lemma leancodegen_rtl_program_external :
    leancodegen_rtl_program =
      external_program RTL.function
        leancodegen_external_prelude
        leancodegen_public_identifiers
        20%positive
        leancodegen_rtl_main.
Proof.
  vm_compute.
  reflexivity.
Qed.

Local Opaque leancodegen_external_prelude leancodegen_public_identifiers.

Definition leancodegen_tailcall_main : RTL.function :=
  Tailcall.transf_function leancodegen_rtl_main.

Definition leancodegen_tailcall_program : RTL.program :=
  external_program RTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_tailcall_main.

Lemma leancodegen_tailcall_eq :
    Tailcall.transf_program leancodegen_rtl_program =
      leancodegen_tailcall_program.
Proof.
  rewrite leancodegen_rtl_program_external.
  unfold Tailcall.transf_program, leancodegen_tailcall_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - reflexivity.
Qed.

Definition leancodegen_inlining_main : RTL.function.
Proof.
  let result :=
    (eval vm_compute in
      (Inlining.transf_function
        (Maps.PTree.empty RTL.function)
        leancodegen_tailcall_main)) in
  lazymatch result with
  | OK ?function => exact function
  | Error ?message => fail "Inlining returned" message
  end.
Defined.

Lemma leancodegen_inlining_main_eq :
    forall function_environment,
      Inlining.transf_function
          function_environment
          leancodegen_tailcall_main =
        OK leancodegen_inlining_main.
Proof.
  intros function_environment.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_inlining_program : RTL.program :=
  external_program RTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_inlining_main.

Lemma leancodegen_inlining_eq :
    Inlining.transf_program leancodegen_tailcall_program =
      OK leancodegen_inlining_program.
Proof.
  unfold Inlining.transf_program, leancodegen_inlining_program.
  apply transform_partial_program_external.
  - intros external.
    reflexivity.
  - unfold Inlining.transf_fundef, AST.transf_partial_fundef.
    rewrite leancodegen_inlining_main_eq.
    reflexivity.
Qed.

Definition leancodegen_renumber_main : RTL.function :=
  leancodegen_inlining_main.

Lemma leancodegen_inlining_successors_eq:
    RTL.successors_map leancodegen_inlining_main =
      two_node_graph.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_inlining_entrypoint_eq:
    RTL.fn_entrypoint leancodegen_inlining_main = 2%positive.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_renumber_main_eq :
    Renumber.transf_function leancodegen_inlining_main =
      leancodegen_renumber_main.
Proof.
  unfold Renumber.transf_function.
  rewrite leancodegen_inlining_successors_eq.
  rewrite leancodegen_inlining_entrypoint_eq.
  rewrite two_node_postorder_eq.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_renumber_program : RTL.program :=
  external_program RTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_renumber_main.

Lemma leancodegen_renumber_eq :
    Renumber.transf_program leancodegen_inlining_program =
      leancodegen_renumber_program.
Proof.
  unfold Renumber.transf_program, leancodegen_renumber_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - unfold Renumber.transf_fundef, AST.transf_fundef.
    rewrite leancodegen_renumber_main_eq.
    reflexivity.
Qed.

Definition leancodegen_constprop_main : RTL.function :=
  leancodegen_renumber_main.

Lemma leancodegen_constprop_main_eq:
  Constprop.transf_function
      (Maps.PTree.empty ValueDomain.ablock)
      leancodegen_renumber_main =
    leancodegen_constprop_main.
Proof.
  unfold leancodegen_constprop_main, leancodegen_renumber_main.
  unfold Constprop.transf_function, leancodegen_inlining_main.
  simpl.
  unfold Constprop.transf_instr.
  match goal with
  | |- context [
      match Maps.PMap.get ?pc ?analysis with _ => _ end] =>
      destruct (Maps.PMap.get pc analysis) eqn:Hoperation
  end.
  all:
    match goal with
    | |- context [
        match Maps.PMap.get ?pc ?analysis with _ => _ end] =>
        destruct (Maps.PMap.get pc analysis) eqn:Hreturn
    end.
  all: simpl.
  all: unfold Constprop.successor.
  all: simpl.
  all: reflexivity.
Qed.

Definition leancodegen_constprop_program : RTL.program :=
  external_program RTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_constprop_main.

Lemma leancodegen_constprop_eq:
    Constprop.transf_program leancodegen_renumber_program =
      leancodegen_constprop_program.
Proof.
  unfold Constprop.transf_program.
  unfold leancodegen_renumber_program.
  rewrite rtl_external_program_romem_empty.
  unfold leancodegen_constprop_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - unfold Constprop.transf_fundef, AST.transf_fundef.
    rewrite leancodegen_constprop_main_eq.
    reflexivity.
Qed.

Definition leancodegen_second_renumber_main : RTL.function :=
  leancodegen_constprop_main.

Lemma leancodegen_constprop_successors_eq:
    RTL.successors_map leancodegen_constprop_main =
      two_node_graph.
Proof.
  unfold leancodegen_constprop_main, leancodegen_renumber_main.
  exact leancodegen_inlining_successors_eq.
Qed.

Lemma leancodegen_constprop_entrypoint_eq:
    RTL.fn_entrypoint leancodegen_constprop_main = 2%positive.
Proof.
  unfold leancodegen_constprop_main, leancodegen_renumber_main.
  exact leancodegen_inlining_entrypoint_eq.
Qed.

Lemma leancodegen_second_renumber_main_eq:
    Renumber.transf_function leancodegen_constprop_main =
      leancodegen_second_renumber_main.
Proof.
  unfold Renumber.transf_function.
  rewrite leancodegen_constprop_successors_eq.
  rewrite leancodegen_constprop_entrypoint_eq.
  rewrite two_node_postorder_eq.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_second_renumber_program : RTL.program :=
  external_program RTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_second_renumber_main.

Lemma leancodegen_second_renumber_eq:
    Renumber.transf_program leancodegen_constprop_program =
      leancodegen_second_renumber_program.
Proof.
  unfold Renumber.transf_program, leancodegen_second_renumber_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - unfold Renumber.transf_fundef, AST.transf_fundef.
    rewrite leancodegen_second_renumber_main_eq.
    reflexivity.
Qed.

Lemma leancodegen_cse_code_eq:
  forall definition_map approximations,
    CSE.transf_code
        definition_map
        approximations
        (RTL.fn_code leancodegen_second_renumber_main) =
      RTL.fn_code leancodegen_second_renumber_main.
Proof.
  intros definition_map approximations.
  unfold leancodegen_second_renumber_main, leancodegen_constprop_main,
    leancodegen_renumber_main, leancodegen_inlining_main.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_cse_main_outcome:
  forall definition_map read_only_memory,
    (exists message,
      CSE.transf_function
          definition_map
          read_only_memory
          leancodegen_second_renumber_main =
        Error message) \/
    CSE.transf_function
        definition_map
        read_only_memory
        leancodegen_second_renumber_main =
      OK leancodegen_second_renumber_main.
Proof.
  intros definition_map read_only_memory.
  unfold CSE.transf_function.
  destruct
    (CSE.analyze
      leancodegen_second_renumber_main
      definition_map
      (CSE.vanalyze read_only_memory
        leancodegen_second_renumber_main))
    as [approximations |] eqn:Hanalyze.
  - right.
    rewrite leancodegen_cse_code_eq.
    unfold leancodegen_second_renumber_main, leancodegen_constprop_main,
      leancodegen_renumber_main, leancodegen_inlining_main.
    reflexivity.
  - left.
    eexists.
    reflexivity.
Qed.

Lemma leancodegen_cse_program_outcome:
    (exists message,
      CSE.transf_program leancodegen_second_renumber_program =
        Error message) \/
    CSE.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program.
Proof.
  unfold CSE.transf_program.
  unfold leancodegen_second_renumber_program.
  rewrite rtl_external_program_romem_empty.
  destruct
    (leancodegen_cse_main_outcome
      (AST.prog_defmap
        (external_program RTL.function
          leancodegen_external_prelude
          leancodegen_public_identifiers
          20%positive
          leancodegen_second_renumber_main))
      (Maps.PTree.empty ValueDomain.ablock))
    as [[message Hfailure] | Hsuccess].
  - left.
    assert
      (CSE.transf_fundef
          (AST.prog_defmap
            (external_program RTL.function
              leancodegen_external_prelude
              leancodegen_public_identifiers
              20%positive
              leancodegen_second_renumber_main))
          (Maps.PTree.empty ValueDomain.ablock)
          (AST.Internal leancodegen_second_renumber_main) =
        Error message)
      as Hmain_failure.
    {
      unfold CSE.transf_fundef, AST.transf_partial_fundef.
      rewrite Hfailure.
      reflexivity.
    }
    destruct
      (@transform_partial_program_external_error
        RTL.function
        RTL.function
        (CSE.transf_fundef
          (AST.prog_defmap
            (external_program RTL.function
              leancodegen_external_prelude
              leancodegen_public_identifiers
              20%positive
              leancodegen_second_renumber_main))
          (Maps.PTree.empty ValueDomain.ablock))
        (fun external => eq_refl)
        leancodegen_external_prelude
        leancodegen_public_identifiers
        20%positive
        leancodegen_second_renumber_main
        message
        Hmain_failure)
      as [transformed_message Htransformed].
    exists transformed_message.
    exact Htransformed.
  - right.
    set
      (definition_map :=
        AST.prog_defmap
          (external_program RTL.function
            leancodegen_external_prelude
            leancodegen_public_identifiers
            20%positive
            leancodegen_second_renumber_main))
      in Hsuccess |- *.
    apply transform_partial_program_external.
    + intros external.
      reflexivity.
    + unfold CSE.transf_fundef, AST.transf_partial_fundef.
      unfold definition_map in Hsuccess.
      unfold bind.
      pose proof
        (f_equal
          (fun result : res RTL.function =>
            match result with
            | OK function =>
                OK (AST.Internal function)
            | Error message =>
                Error message
            end)
          Hsuccess)
        as Hmapped.
      simpl in Hmapped.
      exact Hmapped.
Qed.

Lemma leancodegen_deadcode_operation_node:
    Maps.PTree.get
        2%positive
        (RTL.fn_code leancodegen_second_renumber_main) =
      Some
        (RTL.Iop
          (Op.Ointconst Integers.Int.zero)
          nil
          1%positive
          1%positive).
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_deadcode_return_node:
    Maps.PTree.get
        1%positive
        (RTL.fn_code leancodegen_second_renumber_main) =
      Some (RTL.Ireturn (Some 1%positive)).
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_deadcode_result_needed:
  forall definition_map approximations analysis,
    Deadcode.analyze
        leancodegen_second_renumber_main
        definition_map
        approximations =
      Some analysis ->
    NeedDomain.nreg
        (fst (Maps.PMap.get 2%positive analysis))
        1%positive <>
      NeedDomain.Nothing.
Proof.
  intros definition_map approximations analysis Hanalyze.
  assert
    (Hedge:
      NeedDomain.NA.ge
        (Maps.PMap.get 2%positive analysis)
        (Deadcode.transfer
          leancodegen_second_renumber_main
          definition_map
          approximations
          1%positive
          (Maps.PMap.get 1%positive analysis))).
  {
    unfold Deadcode.analyze in Hanalyze.
    eapply Deadcode.DS.fixpoint_solution.
    - exact Hanalyze.
    - exact leancodegen_deadcode_operation_node.
    - simpl.
      auto.
    - intros node after Hmissing.
      unfold Deadcode.transfer.
      rewrite Hmissing.
      destruct after.
      apply Deadcode.DS.L.eq_refl.
  }
  unfold Deadcode.transfer in Hedge.
  rewrite leancodegen_deadcode_return_node in Hedge.
  destruct
    (Maps.PMap.get 2%positive analysis)
    as [operation_environment operation_memory]
    eqn:Hoperation.
  destruct
    (Maps.PMap.get 1%positive analysis)
    as [return_environment return_memory]
    eqn:Hreturn.
  simpl in Hedge.
  destruct Hedge as [Henvironment Hmemory].
  specialize (Henvironment 1%positive).
  unfold Deadcode.add_opt_need_all, Deadcode.add_need_all in Henvironment.
  pose proof
    (NeedDomain.NE.gsspec
      1%positive
      NeedDomain.All
      return_environment
      1%positive)
    as Hset.
  simpl in Hset.
  unfold NeedDomain.NVal.eq in Hset.
  assert
    (Hneeded:
      NeedDomain.NVal.ge
        (NeedDomain.NE.get 1%positive operation_environment)
        NeedDomain.All).
  {
    eapply NeedDomain.NVal.ge_trans.
    - exact Henvironment.
    - apply NeedDomain.NVal.ge_refl.
      exact Hset.
  }
  unfold NeedDomain.nreg.
  intros Hdead.
  simpl in Hdead.
  rewrite Hdead in Hneeded.
  inversion Hneeded.
Qed.

Lemma leancodegen_deadcode_code_eq:
  forall definition_map approximations analysis,
    Deadcode.analyze
        leancodegen_second_renumber_main
        definition_map
        approximations =
      Some analysis ->
    Maps.PTree.map
        (Deadcode.transf_instr
          definition_map
          approximations
          analysis)
        (RTL.fn_code leancodegen_second_renumber_main) =
      RTL.fn_code leancodegen_second_renumber_main.
Proof.
  intros definition_map approximations analysis Hanalyze.
  pose proof
    (leancodegen_deadcode_result_needed
      definition_map
      approximations
      analysis
      Hanalyze)
    as Hneeded.
  unfold leancodegen_second_renumber_main, leancodegen_constprop_main,
    leancodegen_renumber_main, leancodegen_inlining_main.
  simpl.
  unfold Deadcode.transf_instr.
  replace (Maps.PTree.prev 2%positive) with 2%positive by reflexivity.
  destruct
    (NeedDomain.nreg
      (fst (Maps.PMap.get 2%positive analysis))
      1%positive)
    as [|mask|mask64|]
    eqn:Hresult.
  - contradiction.
  - unfold Deadcode.is_dead, Deadcode.is_int_zero.
    simpl.
    destruct (Integers.Int.eq mask Integers.Int.zero);
      reflexivity.
  - unfold Deadcode.is_dead, Deadcode.is_int_zero.
    simpl.
    reflexivity.
  - unfold Deadcode.is_dead, Deadcode.is_int_zero.
    simpl.
    reflexivity.
Qed.

Lemma leancodegen_deadcode_main_outcome:
  forall definition_map read_only_memory,
    (exists message,
      Deadcode.transf_function
          definition_map
          read_only_memory
          leancodegen_second_renumber_main =
        Error message) \/
    Deadcode.transf_function
        definition_map
        read_only_memory
        leancodegen_second_renumber_main =
      OK leancodegen_second_renumber_main.
Proof.
  intros definition_map read_only_memory.
  unfold Deadcode.transf_function.
  set
    (approximations :=
      ValueAnalysis.analyze
        read_only_memory
        leancodegen_second_renumber_main).
  destruct
    (Deadcode.analyze
      leancodegen_second_renumber_main
      definition_map
      approximations)
    as [analysis |]
    eqn:Hanalyze.
  - right.
    rewrite
      (leancodegen_deadcode_code_eq
        definition_map
        approximations
        analysis
        Hanalyze).
    unfold leancodegen_second_renumber_main, leancodegen_constprop_main,
      leancodegen_renumber_main, leancodegen_inlining_main.
    reflexivity.
  - left.
    eexists.
    reflexivity.
Qed.

Lemma leancodegen_deadcode_program_outcome:
    (exists message,
      Deadcode.transf_program leancodegen_second_renumber_program =
        Error message) \/
    Deadcode.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program.
Proof.
  unfold Deadcode.transf_program.
  unfold leancodegen_second_renumber_program.
  rewrite rtl_external_program_romem_empty.
  destruct
    (leancodegen_deadcode_main_outcome
      (AST.prog_defmap
        (external_program RTL.function
          leancodegen_external_prelude
          leancodegen_public_identifiers
          20%positive
          leancodegen_second_renumber_main))
      (Maps.PTree.empty ValueDomain.ablock))
    as [[message Hfailure] | Hsuccess].
  - left.
    assert
      (Deadcode.transf_fundef
          (AST.prog_defmap
            (external_program RTL.function
              leancodegen_external_prelude
              leancodegen_public_identifiers
              20%positive
              leancodegen_second_renumber_main))
          (Maps.PTree.empty ValueDomain.ablock)
          (AST.Internal leancodegen_second_renumber_main) =
        Error message)
      as Hmain_failure.
    {
      unfold Deadcode.transf_fundef, AST.transf_partial_fundef.
      rewrite Hfailure.
      reflexivity.
    }
    destruct
      (@transform_partial_program_external_error
        RTL.function
        RTL.function
        (Deadcode.transf_fundef
          (AST.prog_defmap
            (external_program RTL.function
              leancodegen_external_prelude
              leancodegen_public_identifiers
              20%positive
              leancodegen_second_renumber_main))
          (Maps.PTree.empty ValueDomain.ablock))
        (fun external => eq_refl)
        leancodegen_external_prelude
        leancodegen_public_identifiers
        20%positive
        leancodegen_second_renumber_main
        message
        Hmain_failure)
      as [transformed_message Htransformed].
    exists transformed_message.
    exact Htransformed.
  - right.
    set
      (definition_map :=
        AST.prog_defmap
          (external_program RTL.function
            leancodegen_external_prelude
            leancodegen_public_identifiers
            20%positive
            leancodegen_second_renumber_main))
      in Hsuccess |- *.
    apply transform_partial_program_external.
    + intros external.
      reflexivity.
    + unfold Deadcode.transf_fundef, AST.transf_partial_fundef.
      unfold definition_map in Hsuccess.
      unfold bind.
      pose proof
        (f_equal
          (fun result : res RTL.function =>
            match result with
            | OK function =>
                OK (AST.Internal function)
            | Error message =>
                Error message
            end)
          Hsuccess)
        as Hmapped.
      simpl in Hmapped.
      exact Hmapped.
Qed.

Local Transparent leancodegen_external_prelude leancodegen_public_identifiers.

Definition leancodegen_unusedglob_map : Unusedglob.prog_map :=
  AST.prog_defmap leancodegen_second_renumber_program.

Fixpoint leancodegen_unusedglob_walk
    (remaining : nat)
    (work : Unusedglob.workset) :
    Unusedglob.workset :=
  match remaining with
  | O => work
  | S remaining' =>
      match Unusedglob.iter_step leancodegen_unusedglob_map work with
      | inl _ => work
      | inr next =>
          leancodegen_unusedglob_walk remaining' next
      end
  end.

Definition leancodegen_unusedglob_final_workset : Unusedglob.workset :=
  leancodegen_unusedglob_walk
    20
    (Unusedglob.initial_workset leancodegen_second_renumber_program).

Definition leancodegen_unusedglob_used : Unusedglob.IS.t :=
  Unusedglob.w_seen leancodegen_unusedglob_final_workset.

Lemma leancodegen_unusedglob_finishes:
    prim_iter_finishes
      (Unusedglob.iter_step leancodegen_unusedglob_map)
      PrimIter.num_iterations
      (Unusedglob.initial_workset leancodegen_second_renumber_program)
      leancodegen_unusedglob_used.
Proof.
  unfold leancodegen_unusedglob_used, leancodegen_unusedglob_final_workset.
  do 20
    (eapply prim_iter_finishes_next;
      [ vm_compute; discriminate
      | vm_compute; reflexivity
      | ]).
  eapply prim_iter_finishes_done.
  - vm_compute.
    discriminate.
  - vm_compute.
    reflexivity.
Qed.

Lemma leancodegen_unusedglob_used_globals_eq:
    Unusedglob.used_globals
        leancodegen_second_renumber_program
        leancodegen_unusedglob_map =
      Some leancodegen_unusedglob_used.
Proof.
  unfold Unusedglob.used_globals.
  apply prim_iterate_eq_of_finishes.
  exact leancodegen_unusedglob_finishes.
Qed.

Lemma leancodegen_unusedglob_eq:
    Unusedglob.transform_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program.
Proof.
  unfold Unusedglob.transform_program.
  change
    (match
      Unusedglob.used_globals
        leancodegen_second_renumber_program
        leancodegen_unusedglob_map
    with
    | None =>
        Error (msg "Unusedglob: analysis failed")
    | Some used =>
        if
          Unusedglob.IS.for_all
            (Unusedglob.global_defined
              leancodegen_second_renumber_program
              leancodegen_unusedglob_map)
            used
        then
          OK
            {|
              AST.prog_defs :=
                Unusedglob.filter_globdefs
                  used
                  nil
                  (List.rev
                    (AST.prog_defs
                      leancodegen_second_renumber_program));
              AST.prog_public :=
                AST.prog_public leancodegen_second_renumber_program;
              AST.prog_main :=
                AST.prog_main leancodegen_second_renumber_program
            |}
        else
          Error (msg "Unusedglob: reference to undefined global")
    end =
      OK leancodegen_second_renumber_program).
  rewrite leancodegen_unusedglob_used_globals_eq.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_ltl_code : LTL.code :=
  Maps.PTree.set
    3%positive
    [LTL.Lbranch 2%positive]
    (Maps.PTree.set
      2%positive
      [LTL.Lop (Op.Ointconst Integers.Int.zero) nil Machregs.AX;
       LTL.Lbranch 1%positive]
      (Maps.PTree.set
        1%positive
        [LTL.Lreturn]
        (Maps.PTree.empty LTL.bblock))).

Definition leancodegen_ltl_main : LTL.function :=
  {|
    LTL.fn_sig := RTL.fn_sig leancodegen_second_renumber_main;
    LTL.fn_stacksize := 0%Z;
    LTL.fn_code := leancodegen_ltl_code;
    LTL.fn_entrypoint := 3%positive
  |}.

Lemma leancodegen_ltl_pair_codes_eq:
    Allocation.pair_codes
        leancodegen_second_renumber_main
        leancodegen_ltl_main =
      Maps.PTree.set
        2%positive
        (Allocation.BSop
          (Op.Ointconst Integers.Int.zero)
          nil
          1%positive
          nil
          nil
          Machregs.AX
          nil
          1%positive)
        (Maps.PTree.set
          1%positive
          (Allocation.BSreturn (Some 1%positive) nil)
          (Maps.PTree.empty Allocation.block_shape)).
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma leancodegen_ltl_pair_entrypoints_eq:
    Allocation.pair_entrypoints
        leancodegen_second_renumber_main
        leancodegen_ltl_main =
      Some nil.
Proof.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_allocation_regenv : RTLtyping.regenv :=
  RTLtyping.S.makeassign
    {|
      RTLtyping.S.te_typ :=
        Maps.PTree.set
          1%positive
          AST.Tint
          (Maps.PTree.empty AST.typ);
      RTLtyping.S.te_equ := nil
    |}.

Lemma leancodegen_allocation_regenv_eq:
    RTLtyping.type_function leancodegen_second_renumber_main =
      OK leancodegen_allocation_regenv.
Proof.
  cbv -[RTLtyping.S.solve].
  unfold RTLtyping.S.solve at 1.
  rewrite RTLtyping.S.solve_constraints_equation.
  cbv.
  reflexivity.
Qed.

Definition leancodegen_allocation_return_eqs : Allocation.eqs :=
  Allocation.add_equation
    (Allocation.Eq
      Allocation.Full
      1%positive
      (Locations.R Machregs.AX))
    Allocation.empty_eqs.

Definition leancodegen_allocation_analysis : Maps.PMap.t Allocation.LEq.t :=
  Maps.PMap.set
    2%positive
    (OK leancodegen_allocation_return_eqs)
    (Maps.PMap.init (OK Allocation.empty_eqs)).

Lemma leancodegen_allocation_check_entrypoints_eq:
    Allocation.check_entrypoints
        leancodegen_second_renumber_main
        leancodegen_ltl_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main)
        leancodegen_allocation_analysis =
      OK tt.
Proof.
  vm_compute.
  destruct Archi.win64;
    reflexivity.
Qed.

Lemma leancodegen_allocation_check_function_of_analysis:
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis ->
    Allocation.check_function
        leancodegen_second_renumber_main
        leancodegen_ltl_main
        leancodegen_allocation_regenv =
      OK tt.
Proof.
  intro Hanalyze.
  unfold Allocation.check_function.
  rewrite Hanalyze.
  exact leancodegen_allocation_check_entrypoints_eq.
Qed.

Lemma leancodegen_allocation_transf_function_of_invocation:
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main ->
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis ->
    Allocation.transf_function leancodegen_second_renumber_main =
      OK leancodegen_ltl_main.
Proof.
  intros Hregalloc Hanalyze.
  unfold Allocation.transf_function.
  rewrite leancodegen_allocation_regenv_eq.
  rewrite Hregalloc.
  rewrite
    (leancodegen_allocation_check_function_of_analysis Hanalyze).
  reflexivity.
Qed.

Definition leancodegen_ltl_program : LTL.program :=
  external_program LTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_ltl_main.

Lemma leancodegen_allocation_program_of_invocation:
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main ->
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis ->
    Allocation.transf_program leancodegen_second_renumber_program =
      OK leancodegen_ltl_program.
Proof.
  intros Hregalloc Hanalyze.
  unfold Allocation.transf_program.
  unfold leancodegen_second_renumber_program, leancodegen_ltl_program.
  apply transform_partial_program_external.
  - intros external.
    reflexivity.
  - unfold Allocation.transf_fundef, AST.transf_partial_fundef.
    rewrite
      (leancodegen_allocation_transf_function_of_invocation
        Hregalloc
        Hanalyze).
    reflexivity.
Qed.

Definition leancodegen_tunneled_main : LTL.function :=
  {|
    LTL.fn_sig := LTL.fn_sig leancodegen_ltl_main;
    LTL.fn_stacksize := LTL.fn_stacksize leancodegen_ltl_main;
    LTL.fn_code := leancodegen_ltl_code;
    LTL.fn_entrypoint := 2%positive
  |}.

Lemma leancodegen_tunnel_repr_one:
    Tunneling.U.repr
        (Tunneling.U.union
          Tunneling.U.empty
          3%positive
          2%positive)
        1%positive =
      1%positive.
Proof.
  rewrite Tunneling.U.repr_union_1.
  - apply Tunneling.U.repr_empty.
  - repeat rewrite Tunneling.U.repr_empty.
    discriminate.
Qed.

Lemma leancodegen_tunnel_repr_two:
    Tunneling.U.repr
        (Tunneling.U.union
          Tunneling.U.empty
          3%positive
          2%positive)
        2%positive =
      2%positive.
Proof.
  rewrite Tunneling.U.repr_union_3.
  apply Tunneling.U.repr_empty.
Qed.

Lemma leancodegen_tunnel_repr_three:
    Tunneling.U.repr
        (Tunneling.U.union
          Tunneling.U.empty
          3%positive
          2%positive)
        3%positive =
      2%positive.
Proof.
  rewrite Tunneling.U.repr_union_2.
  - apply Tunneling.U.repr_empty.
  - repeat rewrite Tunneling.U.repr_empty.
    reflexivity.
Qed.

Lemma leancodegen_tunneled_main_eq:
    Tunneling.tunnel_function leancodegen_ltl_main =
      leancodegen_tunneled_main.
Proof.
  unfold Tunneling.tunnel_function, Tunneling.record_gotos.
  rewrite Tunneling.record_conds_equation.
  vm_compute.
  rewrite leancodegen_tunnel_repr_one.
  rewrite leancodegen_tunnel_repr_two.
  rewrite leancodegen_tunnel_repr_three.
  reflexivity.
Qed.

Definition leancodegen_tunneled_program : LTL.program :=
  external_program LTL.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_tunneled_main.

Lemma leancodegen_tunneled_program_eq:
    Tunneling.tunnel_program leancodegen_ltl_program =
      leancodegen_tunneled_program.
Proof.
  unfold Tunneling.tunnel_program.
  unfold leancodegen_ltl_program, leancodegen_tunneled_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - unfold Tunneling.tunnel_fundef, AST.transf_fundef.
    rewrite leancodegen_tunneled_main_eq.
    reflexivity.
Qed.

Definition leancodegen_linear_reach : Maps.PMap.t bool :=
  Maps.PMap.set
    1%positive
    true
    (Maps.PMap.set
      2%positive
      true
      (Maps.PMap.init false)).

Lemma leancodegen_reachable_trace:
    prim_iter_finishes
      (Linearize.DS.step
        (LTL.fn_code leancodegen_tunneled_main)
        LTL.successors_block
        (fun (_ : positive) (reachable : bool) => reachable))
      PrimIter.num_iterations
      (Linearize.DS.start_state
        (LTL.fn_entrypoint leancodegen_tunneled_main)
        true)
      leancodegen_linear_reach.
Proof.
  eapply prim_iter_finishes_next.
  - vm_compute.
    discriminate.
  - vm_compute.
    reflexivity.
  - eapply prim_iter_finishes_next.
    + vm_compute.
      discriminate.
    + vm_compute.
      reflexivity.
    + eapply prim_iter_finishes_done.
      * vm_compute.
        discriminate.
      * vm_compute.
        reflexivity.
Qed.

Lemma leancodegen_reachable_eq:
    Linearize.reachable_aux leancodegen_tunneled_main =
      Some leancodegen_linear_reach.
Proof.
  unfold Linearize.reachable_aux, Linearize.DS.fixpoint.
  unfold Linearize.DS.fixpoint_from.
  apply prim_iterate_eq_of_finishes.
  exact leancodegen_reachable_trace.
Qed.

Definition leancodegen_linear_enumeration : list LTL.node :=
  [2%positive; 1%positive].

Definition leancodegen_linear_main : Linear.function :=
  {|
    Linear.fn_sig := LTL.fn_sig leancodegen_tunneled_main;
    Linear.fn_stacksize := LTL.fn_stacksize leancodegen_tunneled_main;
    Linear.fn_code :=
      [Linear.Llabel 2%positive;
       Linear.Lop
         (Op.Ointconst Integers.Int.zero)
         nil
         Machregs.AX;
       Linear.Llabel 1%positive;
       Linear.Lreturn]
  |}.

Lemma leancodegen_linearize_main_of_invocation:
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration ->
    Linearize.transf_function leancodegen_tunneled_main =
      OK leancodegen_linear_main.
Proof.
  intro Henumerate.
  unfold Linearize.transf_function, Linearize.enumerate.
  unfold Linearize.reachable.
  rewrite leancodegen_reachable_eq.
  rewrite Henumerate.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_linear_program : Linear.program :=
  external_program Linear.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_linear_main.

Lemma leancodegen_linearize_program_of_invocation:
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration ->
    Linearize.transf_program leancodegen_tunneled_program =
      OK leancodegen_linear_program.
Proof.
  intro Henumerate.
  unfold Linearize.transf_program.
  unfold leancodegen_tunneled_program, leancodegen_linear_program.
  apply transform_partial_program_external.
  - intros external.
    reflexivity.
  - unfold Linearize.transf_fundef, AST.transf_partial_fundef.
    rewrite
      (leancodegen_linearize_main_of_invocation
        Henumerate).
    reflexivity.
Qed.

Definition leancodegen_clean_linear_main : Linear.function :=
  {|
    Linear.fn_sig := Linear.fn_sig leancodegen_linear_main;
    Linear.fn_stacksize := Linear.fn_stacksize leancodegen_linear_main;
    Linear.fn_code :=
      [Linear.Lop
         (Op.Ointconst Integers.Int.zero)
         nil
         Machregs.AX;
       Linear.Lreturn]
  |}.

Lemma leancodegen_cleanup_labels_main_eq:
    CleanupLabels.transf_function leancodegen_linear_main =
      leancodegen_clean_linear_main.
Proof.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_clean_linear_program : Linear.program :=
  external_program Linear.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_clean_linear_main.

Lemma leancodegen_cleanup_labels_program_eq:
    CleanupLabels.transf_program leancodegen_linear_program =
      leancodegen_clean_linear_program.
Proof.
  unfold CleanupLabels.transf_program.
  unfold leancodegen_linear_program, leancodegen_clean_linear_program.
  apply transform_program_external.
  - intros external.
    reflexivity.
  - unfold CleanupLabels.transf_fundef, AST.transf_fundef.
    rewrite leancodegen_cleanup_labels_main_eq.
    reflexivity.
Qed.

Definition leancodegen_mach_main : Mach.function :=
  {|
    Mach.fn_sig := Linear.fn_sig leancodegen_clean_linear_main;
    Mach.fn_code :=
      [Mach.Mop
         (Op.Ointconst Integers.Int.zero)
         nil
         Machregs.AX;
       Mach.Mreturn];
    Mach.fn_stacksize := 16%Z;
    Mach.fn_link_ofs := Integers.Ptrofs.repr 0;
    Mach.fn_retaddr_ofs := Integers.Ptrofs.repr 8
  |}.

Lemma leancodegen_stacking_main_eq:
    Archi.win64 = false ->
    Stacking.transf_function leancodegen_clean_linear_main =
      OK leancodegen_mach_main.
Proof.
  intro Hwin64.
  unfold Stacking.transf_function.
  unfold Stacklayout.make_env, Stacklayout.fe_ofs_arg.
  rewrite Hwin64.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_mach_program : Mach.program :=
  external_program Mach.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_mach_main.

Lemma leancodegen_stacking_program_eq:
    Archi.win64 = false ->
    Stacking.transf_program leancodegen_clean_linear_program =
      OK leancodegen_mach_program.
Proof.
  intro Hwin64.
  unfold Stacking.transf_program.
  unfold leancodegen_clean_linear_program, leancodegen_mach_program.
  apply transform_partial_program_external.
  - intros external.
    reflexivity.
  - unfold Stacking.transf_fundef, AST.transf_partial_fundef.
    rewrite (leancodegen_stacking_main_eq Hwin64).
    reflexivity.
Qed.

Definition leancodegen_asm_main : Asm.function :=
  {|
    Asm.fn_sig := Mach.fn_sig leancodegen_mach_main;
    Asm.fn_code :=
      [Asm.Pallocframe
         16%Z
         (Integers.Ptrofs.repr 8)
         (Integers.Ptrofs.repr 0);
       Asm.Pxorl_r Asm.RAX;
       Asm.Pfreeframe
         16%Z
         (Integers.Ptrofs.repr 8)
         (Integers.Ptrofs.repr 0);
       Asm.Pret]
  |}.

Lemma leancodegen_asmgen_main_eq:
    Asmgen.transf_function leancodegen_mach_main =
      OK leancodegen_asm_main.
Proof.
  vm_compute.
  reflexivity.
Qed.

Definition leancodegen_asm_program : Asm.program :=
  external_program Asm.function
    leancodegen_external_prelude
    leancodegen_public_identifiers
    20%positive
    leancodegen_asm_main.

Lemma leancodegen_asmgen_program_eq:
    Asmgen.transf_program leancodegen_mach_program =
      OK leancodegen_asm_program.
Proof.
  unfold Asmgen.transf_program.
  unfold leancodegen_mach_program, leancodegen_asm_program.
  apply transform_partial_program_external.
  - intros external.
    reflexivity.
  - unfold Asmgen.transf_fundef, AST.transf_partial_fundef.
    rewrite leancodegen_asmgen_main_eq.
    reflexivity.
Qed.
