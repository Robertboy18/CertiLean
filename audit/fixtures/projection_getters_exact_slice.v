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
  Definition source_file := "projection_getters_exact_slice.c".
  Definition normalized := false.
End Info.

Definition __189 : ident := $"_189".
Definition __193 : ident := $"_193".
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
Definition _i : ident := $"i".
Definition _index : ident := $"index".
Definition _lean_ctor_get : ident := $"lean_ctor_get".
Definition _lean_ctor_get_float : ident := $"lean_ctor_get_float".
Definition _lean_ctor_get_float32 : ident := $"lean_ctor_get_float32".
Definition _lean_ctor_get_uint16 : ident := $"lean_ctor_get_uint16".
Definition _lean_ctor_get_uint32 : ident := $"lean_ctor_get_uint32".
Definition _lean_ctor_get_uint64 : ident := $"lean_ctor_get_uint64".
Definition _lean_ctor_get_uint8 : ident := $"lean_ctor_get_uint8".
Definition _lean_ctor_get_usize : ident := $"lean_ctor_get_usize".
Definition _lean_ctor_obj_cptr : ident := $"lean_ctor_obj_cptr".
Definition _lean_to_ctor : ident := $"lean_to_ctor".
Definition _leancodegen_float32_projection_probe : ident := $"leancodegen_float32_projection_probe".
Definition _leancodegen_float_projection_probe : ident := $"leancodegen_float_projection_probe".
Definition _leancodegen_object_projection_probe : ident := $"leancodegen_object_projection_probe".
Definition _leancodegen_uint16_projection_probe : ident := $"leancodegen_uint16_projection_probe".
Definition _leancodegen_uint32_projection_probe : ident := $"leancodegen_uint32_projection_probe".
Definition _leancodegen_uint64_projection_probe : ident := $"leancodegen_uint64_projection_probe".
Definition _leancodegen_uint8_projection_probe : ident := $"leancodegen_uint8_projection_probe".
Definition _leancodegen_usize_projection_probe : ident := $"leancodegen_usize_projection_probe".
Definition _m_cs_sz : ident := $"m_cs_sz".
Definition _m_header : ident := $"m_header".
Definition _m_objs : ident := $"m_objs".
Definition _m_other : ident := $"m_other".
Definition _m_rc : ident := $"m_rc".
Definition _m_tag : ident := $"m_tag".
Definition _main : ident := $"main".
Definition _o : ident := $"o".
Definition _object : ident := $"object".
Definition _offset : ident := $"offset".
Definition _t'1 : ident := 128%positive.

Definition f_lean_to_ctor := {|
  fn_return := (tptr (Tstruct __193 noattr));
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar _o (tptr (Tstruct __189 noattr)))
                 (tptr (Tstruct __193 noattr)))))
|}.

Definition f_lean_ctor_obj_cptr := {|
  fn_return := (tptr (tptr (Tstruct __189 noattr)));
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (Tstruct __193 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_to_ctor (Tfunction ((tptr (Tstruct __189 noattr)) :: nil)
                          (tptr (Tstruct __193 noattr)) cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Efield
                   (Ederef (Etempvar _t'1 (tptr (Tstruct __193 noattr)))
                     (Tstruct __193 noattr)) _m_objs
                   (tarray (tptr (Tstruct __189 noattr)) 0)))))
|}.

Definition f_lean_ctor_get := {|
  fn_return := (tptr (Tstruct __189 noattr));
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_i, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ebinop Oadd
                     (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                     (Etempvar _i tuint)
                     (tptr (tptr (Tstruct __189 noattr))))
                   (tptr (Tstruct __189 noattr))))))
|}.

Definition f_lean_ctor_get_usize := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_i, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                       (Etempvar _i tuint)
                       (tptr (tptr (Tstruct __189 noattr)))) (tptr tulong))
                   tulong))))
|}.

Definition f_lean_ctor_get_uint8 := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tuchar)) tuchar))))
|}.

Definition f_lean_ctor_get_uint16 := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tushort)) tushort))))
|}.

Definition f_lean_ctor_get_uint32 := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tuint)) tuint))))
|}.

Definition f_lean_ctor_get_uint64 := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tulong)) tulong))))
|}.

Definition f_lean_ctor_get_float := {|
  fn_return := tdouble;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tdouble)) tdouble))))
|}.

Definition f_lean_ctor_get_float32 := {|
  fn_return := tfloat;
  fn_callconv := cc_default;
  fn_params := ((_o, (tptr (Tstruct __189 noattr))) :: (_offset, tuint) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (tptr (Tstruct __189 noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_obj_cptr (Tfunction
                                ((tptr (Tstruct __189 noattr)) :: nil)
                                (tptr (tptr (Tstruct __189 noattr)))
                                cc_default))
    ((Etempvar _o (tptr (Tstruct __189 noattr))) :: nil))
  (Sreturn (Some (Ederef
                   (Ecast
                     (Ebinop Oadd
                       (Ecast
                         (Etempvar _t'1 (tptr (tptr (Tstruct __189 noattr))))
                         (tptr tuchar)) (Etempvar _offset tuint)
                       (tptr tuchar)) (tptr tfloat)) tfloat))))
|}.

Definition f_leancodegen_object_projection_probe := {|
  fn_return := (tptr (Tstruct __189 noattr));
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_index, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, (tptr (Tstruct __189 noattr))) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get (Tfunction
                           ((tptr (Tstruct __189 noattr)) :: tuint :: nil)
                           (tptr (Tstruct __189 noattr)) cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _index tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 (tptr (Tstruct __189 noattr))))))
|}.

Definition f_leancodegen_usize_projection_probe := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_index, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_usize (Tfunction
                                 ((tptr (Tstruct __189 noattr)) :: tuint ::
                                  nil) tulong cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _index tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition f_leancodegen_float_projection_probe := {|
  fn_return := tdouble;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tdouble) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_float (Tfunction
                                 ((tptr (Tstruct __189 noattr)) :: tuint ::
                                  nil) tdouble cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tdouble))))
|}.

Definition f_leancodegen_float32_projection_probe := {|
  fn_return := tfloat;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tfloat) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_float32 (Tfunction
                                   ((tptr (Tstruct __189 noattr)) :: tuint ::
                                    nil) tfloat cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tfloat))))
|}.

Definition f_leancodegen_uint8_projection_probe := {|
  fn_return := tuchar;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_uint8 (Tfunction
                                 ((tptr (Tstruct __189 noattr)) :: tuint ::
                                  nil) tuchar cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tuchar))))
|}.

Definition f_leancodegen_uint16_projection_probe := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tushort) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_uint16 (Tfunction
                                  ((tptr (Tstruct __189 noattr)) :: tuint ::
                                   nil) tushort cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tushort))))
|}.

Definition f_leancodegen_uint32_projection_probe := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_uint32 (Tfunction
                                  ((tptr (Tstruct __189 noattr)) :: tuint ::
                                   nil) tuint cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tuint))))
|}.

Definition f_leancodegen_uint64_projection_probe := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_object, (tptr (Tstruct __189 noattr))) ::
                (_offset, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _lean_ctor_get_uint64 (Tfunction
                                  ((tptr (Tstruct __189 noattr)) :: tuint ::
                                   nil) tulong cc_default))
    ((Etempvar _object (tptr (Tstruct __189 noattr))) ::
     (Etempvar _offset tuint) :: nil))
  (Sreturn (Some (Etempvar _t'1 tulong))))
|}.

Definition composites : list composite_definition :=
(Composite __189 Struct
   (Member_plain _m_rc tint ::
    Member_bitfield _m_cs_sz I32 Unsigned noattr 16 false ::
    Member_bitfield _m_other I32 Unsigned noattr 8 false ::
    Member_bitfield _m_tag I32 Unsigned noattr 8 false :: nil)
   noattr ::
 Composite __193 Struct
   (Member_plain _m_header (Tstruct __189 noattr) ::
    Member_plain _m_objs (tarray (tptr (Tstruct __189 noattr)) 0) :: nil)
   noattr :: nil).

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
 (_lean_to_ctor, Gfun(Internal f_lean_to_ctor)) ::
 (_lean_ctor_obj_cptr, Gfun(Internal f_lean_ctor_obj_cptr)) ::
 (_lean_ctor_get, Gfun(Internal f_lean_ctor_get)) ::
 (_lean_ctor_get_usize, Gfun(Internal f_lean_ctor_get_usize)) ::
 (_lean_ctor_get_uint8, Gfun(Internal f_lean_ctor_get_uint8)) ::
 (_lean_ctor_get_uint16, Gfun(Internal f_lean_ctor_get_uint16)) ::
 (_lean_ctor_get_uint32, Gfun(Internal f_lean_ctor_get_uint32)) ::
 (_lean_ctor_get_uint64, Gfun(Internal f_lean_ctor_get_uint64)) ::
 (_lean_ctor_get_float, Gfun(Internal f_lean_ctor_get_float)) ::
 (_lean_ctor_get_float32, Gfun(Internal f_lean_ctor_get_float32)) ::
 (_leancodegen_object_projection_probe, Gfun(Internal f_leancodegen_object_projection_probe)) ::
 (_leancodegen_usize_projection_probe, Gfun(Internal f_leancodegen_usize_projection_probe)) ::
 (_leancodegen_float_projection_probe, Gfun(Internal f_leancodegen_float_projection_probe)) ::
 (_leancodegen_float32_projection_probe, Gfun(Internal f_leancodegen_float32_projection_probe)) ::
 (_leancodegen_uint8_projection_probe, Gfun(Internal f_leancodegen_uint8_projection_probe)) ::
 (_leancodegen_uint16_projection_probe, Gfun(Internal f_leancodegen_uint16_projection_probe)) ::
 (_leancodegen_uint32_projection_probe, Gfun(Internal f_leancodegen_uint32_projection_probe)) ::
 (_leancodegen_uint64_projection_probe, Gfun(Internal f_leancodegen_uint64_projection_probe)) ::
 nil).

Definition public_idents : list ident :=
(_leancodegen_uint64_projection_probe ::
 _leancodegen_uint32_projection_probe ::
 _leancodegen_uint16_projection_probe ::
 _leancodegen_uint8_projection_probe ::
 _leancodegen_float32_projection_probe ::
 _leancodegen_float_projection_probe ::
 _leancodegen_usize_projection_probe ::
 _leancodegen_object_projection_probe :: ___builtin_debug ::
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


