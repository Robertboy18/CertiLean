(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "x86".
  Definition model := "64".
  Definition abi := "standard".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "usize_header_slice.c".
  Definition normalized := false.
End Info.

Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition _a : ident := $"a".
Definition _a1 : ident := $"a1".
Definition _a2 : ident := $"a2".
Definition _b : ident := $"b".
Definition _lean_uint64_add : ident := $"lean_uint64_add".
Definition _lean_uint64_complement : ident := $"lean_uint64_complement".
Definition _lean_uint64_dec_eq : ident := $"lean_uint64_dec_eq".
Definition _lean_uint64_dec_le : ident := $"lean_uint64_dec_le".
Definition _lean_uint64_dec_lt : ident := $"lean_uint64_dec_lt".
Definition _lean_uint64_div : ident := $"lean_uint64_div".
Definition _lean_uint64_land : ident := $"lean_uint64_land".
Definition _lean_uint64_lor : ident := $"lean_uint64_lor".
Definition _lean_uint64_mod : ident := $"lean_uint64_mod".
Definition _lean_uint64_mul : ident := $"lean_uint64_mul".
Definition _lean_uint64_neg : ident := $"lean_uint64_neg".
Definition _lean_uint64_shift_left : ident := $"lean_uint64_shift_left".
Definition _lean_uint64_shift_right : ident := $"lean_uint64_shift_right".
Definition _lean_uint64_sub : ident := $"lean_uint64_sub".
Definition _lean_uint64_to_uint16 : ident := $"lean_uint64_to_uint16".
Definition _lean_uint64_to_uint32 : ident := $"lean_uint64_to_uint32".
Definition _lean_uint64_to_uint8 : ident := $"lean_uint64_to_uint8".
Definition _lean_uint64_to_usize : ident := $"lean_uint64_to_usize".
Definition _lean_uint64_xor : ident := $"lean_uint64_xor".
Definition _lean_usize_add : ident := $"lean_usize_add".
Definition _lean_usize_complement : ident := $"lean_usize_complement".
Definition _lean_usize_dec_eq : ident := $"lean_usize_dec_eq".
Definition _lean_usize_dec_le : ident := $"lean_usize_dec_le".
Definition _lean_usize_dec_lt : ident := $"lean_usize_dec_lt".
Definition _lean_usize_div : ident := $"lean_usize_div".
Definition _lean_usize_land : ident := $"lean_usize_land".
Definition _lean_usize_lor : ident := $"lean_usize_lor".
Definition _lean_usize_mod : ident := $"lean_usize_mod".
Definition _lean_usize_mul : ident := $"lean_usize_mul".
Definition _lean_usize_neg : ident := $"lean_usize_neg".
Definition _lean_usize_shift_left : ident := $"lean_usize_shift_left".
Definition _lean_usize_shift_right : ident := $"lean_usize_shift_right".
Definition _lean_usize_sub : ident := $"lean_usize_sub".
Definition _lean_usize_to_uint16 : ident := $"lean_usize_to_uint16".
Definition _lean_usize_to_uint32 : ident := $"lean_usize_to_uint32".
Definition _lean_usize_to_uint64 : ident := $"lean_usize_to_uint64".
Definition _lean_usize_to_uint8 : ident := $"lean_usize_to_uint8".
Definition _lean_usize_xor : ident := $"lean_usize_xor".
Definition _main : ident := $"main".
Definition _t'1 : ident := 128%positive.

Definition f_lean_usize_add := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oadd (Etempvar _a1 tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_usize_sub := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Osub (Etempvar _a1 tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_usize_mul := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Omul (Etempvar _a1 tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_usize_div := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _a2 tulong)
                 (Econst_int (Int.repr 0) tint) tint)
    (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tulong))
    (Sset _t'1
      (Ecast (Ebinop Odiv (Etempvar _a1 tulong) (Etempvar _a2 tulong) tulong)
        tulong)))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f_lean_usize_mod := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _a2 tulong)
                 (Econst_int (Int.repr 0) tint) tint)
    (Sset _t'1 (Ecast (Etempvar _a1 tulong) tulong))
    (Sset _t'1
      (Ecast (Ebinop Omod (Etempvar _a1 tulong) (Etempvar _a2 tulong) tulong)
        tulong)))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f_lean_usize_land := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oand (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_usize_lor := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oor (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_usize_xor := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oxor (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_usize_shift_left := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oshl (Etempvar _a tulong)
                 (Ebinop Omod (Etempvar _b tulong)
                   (Ebinop Omul (Esizeof tulong tulong)
                     (Econst_int (Int.repr 8) tint) tulong) tulong) tulong)))
|}.

Definition f_lean_usize_shift_right := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oshr (Etempvar _a tulong)
                 (Ebinop Omod (Etempvar _b tulong)
                   (Ebinop Omul (Esizeof tulong tulong)
                     (Econst_int (Int.repr 8) tint) tulong) tulong) tulong)))
|}.

Definition f_lean_usize_complement := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Eunop Onotint (Etempvar _a tulong) tulong)))
|}.

Definition f_lean_usize_neg := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Eunop Oneg (Etempvar _a tulong) tulong)))
|}.

Definition f_lean_usize_dec_eq := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oeq (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_usize_dec_lt := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Olt (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_usize_dec_le := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Ole (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_usize_to_uint8 := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tuchar)))
|}.

Definition f_lean_usize_to_uint16 := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tushort)))
|}.

Definition f_lean_usize_to_uint32 := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tuint)))
|}.

Definition f_lean_usize_to_uint64 := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tulong)))
|}.

Definition f_lean_uint64_add := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oadd (Etempvar _a1 tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_uint64_sub := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Osub (Etempvar _a1 tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_uint64_mul := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Omul
                 (Ebinop Omul (Econst_int (Int.repr 1) tuint)
                   (Etempvar _a1 tulong) tulong) (Etempvar _a2 tulong)
                 tulong)))
|}.

Definition f_lean_uint64_div := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _a2 tulong)
                 (Econst_int (Int.repr 0) tint) tint)
    (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tint) tulong))
    (Sset _t'1
      (Ecast (Ebinop Odiv (Etempvar _a1 tulong) (Etempvar _a2 tulong) tulong)
        tulong)))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f_lean_uint64_mod := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _a2 tulong)
                 (Econst_int (Int.repr 0) tint) tint)
    (Sset _t'1 (Ecast (Etempvar _a1 tulong) tulong))
    (Sset _t'1
      (Ecast (Ebinop Omod (Etempvar _a1 tulong) (Etempvar _a2 tulong) tulong)
        tulong)))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f_lean_uint64_land := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oand (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_uint64_lor := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oor (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_uint64_xor := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oxor (Etempvar _a tulong) (Etempvar _b tulong) tulong)))
|}.

Definition f_lean_uint64_shift_left := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oshl (Etempvar _a tulong)
                 (Ebinop Omod (Etempvar _b tulong)
                   (Econst_int (Int.repr 64) tint) tulong) tulong)))
|}.

Definition f_lean_uint64_shift_right := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: (_b, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oshr (Etempvar _a tulong)
                 (Ebinop Omod (Etempvar _b tulong)
                   (Econst_int (Int.repr 64) tint) tulong) tulong)))
|}.

Definition f_lean_uint64_complement := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Eunop Onotint (Etempvar _a tulong) tulong)))
|}.

Definition f_lean_uint64_neg := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Eunop Oneg (Etempvar _a tulong) tulong)))
|}.

Definition f_lean_uint64_dec_eq := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oeq (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_uint64_dec_lt := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Olt (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_uint64_dec_le := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a1, tulong) :: (_a2, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Ole (Etempvar _a1 tulong) (Etempvar _a2 tulong) tint)))
|}.

Definition f_lean_uint64_to_uint8 := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tuchar)))
|}.

Definition f_lean_uint64_to_uint16 := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tushort)))
|}.

Definition f_lean_uint64_to_uint32 := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tuint)))
|}.

Definition f_lean_uint64_to_usize := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_a, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _a tulong) tulong)))
|}.

Definition composites : list composite_definition :=
nil.

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_lean_usize_add, Gfun(Internal f_lean_usize_add)) ::
 (_lean_usize_sub, Gfun(Internal f_lean_usize_sub)) ::
 (_lean_usize_mul, Gfun(Internal f_lean_usize_mul)) ::
 (_lean_usize_div, Gfun(Internal f_lean_usize_div)) ::
 (_lean_usize_mod, Gfun(Internal f_lean_usize_mod)) ::
 (_lean_usize_land, Gfun(Internal f_lean_usize_land)) ::
 (_lean_usize_lor, Gfun(Internal f_lean_usize_lor)) ::
 (_lean_usize_xor, Gfun(Internal f_lean_usize_xor)) ::
 (_lean_usize_shift_left, Gfun(Internal f_lean_usize_shift_left)) ::
 (_lean_usize_shift_right, Gfun(Internal f_lean_usize_shift_right)) ::
 (_lean_usize_complement, Gfun(Internal f_lean_usize_complement)) ::
 (_lean_usize_neg, Gfun(Internal f_lean_usize_neg)) ::
 (_lean_usize_dec_eq, Gfun(Internal f_lean_usize_dec_eq)) ::
 (_lean_usize_dec_lt, Gfun(Internal f_lean_usize_dec_lt)) ::
 (_lean_usize_dec_le, Gfun(Internal f_lean_usize_dec_le)) ::
 (_lean_usize_to_uint8, Gfun(Internal f_lean_usize_to_uint8)) ::
 (_lean_usize_to_uint16, Gfun(Internal f_lean_usize_to_uint16)) ::
 (_lean_usize_to_uint32, Gfun(Internal f_lean_usize_to_uint32)) ::
 (_lean_usize_to_uint64, Gfun(Internal f_lean_usize_to_uint64)) ::
 (_lean_uint64_add, Gfun(Internal f_lean_uint64_add)) ::
 (_lean_uint64_sub, Gfun(Internal f_lean_uint64_sub)) ::
 (_lean_uint64_mul, Gfun(Internal f_lean_uint64_mul)) ::
 (_lean_uint64_div, Gfun(Internal f_lean_uint64_div)) ::
 (_lean_uint64_mod, Gfun(Internal f_lean_uint64_mod)) ::
 (_lean_uint64_land, Gfun(Internal f_lean_uint64_land)) ::
 (_lean_uint64_lor, Gfun(Internal f_lean_uint64_lor)) ::
 (_lean_uint64_xor, Gfun(Internal f_lean_uint64_xor)) ::
 (_lean_uint64_shift_left, Gfun(Internal f_lean_uint64_shift_left)) ::
 (_lean_uint64_shift_right, Gfun(Internal f_lean_uint64_shift_right)) ::
 (_lean_uint64_complement, Gfun(Internal f_lean_uint64_complement)) ::
 (_lean_uint64_neg, Gfun(Internal f_lean_uint64_neg)) ::
 (_lean_uint64_dec_eq, Gfun(Internal f_lean_uint64_dec_eq)) ::
 (_lean_uint64_dec_lt, Gfun(Internal f_lean_uint64_dec_lt)) ::
 (_lean_uint64_dec_le, Gfun(Internal f_lean_uint64_dec_le)) ::
 (_lean_uint64_to_uint8, Gfun(Internal f_lean_uint64_to_uint8)) ::
 (_lean_uint64_to_uint16, Gfun(Internal f_lean_uint64_to_uint16)) ::
 (_lean_uint64_to_uint32, Gfun(Internal f_lean_uint64_to_uint32)) ::
 (_lean_uint64_to_usize, Gfun(Internal f_lean_uint64_to_usize)) :: nil).

Definition public_idents : list ident :=
(_lean_uint64_to_usize :: _lean_uint64_to_uint32 :: _lean_uint64_to_uint16 ::
 _lean_uint64_to_uint8 :: _lean_uint64_dec_le :: _lean_uint64_dec_lt ::
 _lean_uint64_dec_eq :: _lean_uint64_neg :: _lean_uint64_complement ::
 _lean_uint64_shift_right :: _lean_uint64_shift_left :: _lean_uint64_xor ::
 _lean_uint64_lor :: _lean_uint64_land :: _lean_uint64_mod ::
 _lean_uint64_div :: _lean_uint64_mul :: _lean_uint64_sub ::
 _lean_uint64_add :: _lean_usize_to_uint64 :: _lean_usize_to_uint32 ::
 _lean_usize_to_uint16 :: _lean_usize_to_uint8 :: _lean_usize_dec_le ::
 _lean_usize_dec_lt :: _lean_usize_dec_eq :: _lean_usize_neg ::
 _lean_usize_complement :: _lean_usize_shift_right ::
 _lean_usize_shift_left :: _lean_usize_xor :: _lean_usize_lor ::
 _lean_usize_land :: _lean_usize_mod :: _lean_usize_div :: _lean_usize_mul ::
 _lean_usize_sub :: _lean_usize_add :: ___builtin_debug ::
 ___builtin_write32_reversed :: ___builtin_write16_reversed ::
 ___builtin_read32_reversed :: ___builtin_read16_reversed ::
 ___builtin_fnmsub :: ___builtin_fnmadd :: ___builtin_fmsub ::
 ___builtin_fmadd :: ___builtin_fmin :: ___builtin_fmax ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___builtin_ais_annot :: ___compcert_i64_umulh :: ___compcert_i64_smulh ::
 ___compcert_i64_sar :: ___compcert_i64_shr :: ___compcert_i64_shl ::
 ___compcert_i64_umod :: ___compcert_i64_smod :: ___compcert_i64_udiv ::
 ___compcert_i64_sdiv :: ___compcert_i64_utof :: ___compcert_i64_stof ::
 ___compcert_i64_utod :: ___compcert_i64_stod :: ___compcert_i64_dtou ::
 ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


