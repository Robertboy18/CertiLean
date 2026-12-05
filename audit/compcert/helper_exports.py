#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The export equality of D1 (audit/compcert/README.md, "D1"; run by helper_exports.sh).

usage: helper_exports.py [--rows] LEAN_H OUT X1 X2 ...

For each module Xi, OUT/ExportXi.v is ccomp-cert's Clight export of Xi.c.  The lean.h helpers in
it are its functions f_<name> where <name> is a static inline function of LEAN_H (the patched
lean.h the export was compiled with).  The script writes OUT/CheckXi.v: for each helper that
audit/compcert/HelperBodies.v, HelperAlloc.v or HelperArith.v proves (BODIES below), the lemma that CompCert's
SimplLocals.transf_function of the export's function is that file's body at the export's
identifiers and at the debug wrapper SimplLocals.add_debug_params, by vm_compute in both cases
of CompCert's Parameter Compopts.debug (the flag -g); the lemmas that the composites of the
export are lean.h's lean_object and lean_ctor_object (obj_layout, ctor_layout at the global
environment of the export's program); the lemma export_ctor_size, the size of lean_ctor_object
that HelperAlloc.alloc_ctor_meets takes; and the theorem helper_bodies, their conjunction.  It
prints one line per module and the totals, and exits 1 if a helper is in neither BODIES nor
LEFT, or if the counts differ from EXPECTED: the "26 of 26" of the README is this check.  With
--rows (helper_exports.sh --rows, the certify rows) the counts are printed and not compared.
"""
import re
import sys

O = '(tptr (Tstruct __884 noattr))'
D = 'SimplLocals.add_debug_params'
# helper -> HelperBodies.v body at the export's identifiers (__884 is lean_object, __891
# lean_ctor_object, the anonymous structs of lean.h in every export)
BODIES = {
    'lean_box': f'box_fn {D} _n __884',
    'lean_unbox': f'unbox_fn {D} _o __884',
    'lean_internal_get_rc': f'get_rc_fn {D} _o __884 _m_rc',
    'lean_internal_set_rc': f'set_rc_fn {D} _o _rc __884 _m_rc',
    'lean_internal_sub_rc': f'sub_rc_fn {D} _o _sub __884 _m_rc',
    'lean_usize_mul_checked': f"mul_checked_fn {D} _a _b _t'1 _lean_internal_panic_overflow",
    'lean_usize_add_checked': f'add_checked_fn {D} _a _b _lean_internal_panic_overflow',
    'lean_align': f'align_fn {D} _v _a',
    'lean_ptr_tag': f'ptr_tag_fn {D} _o __884 _m_tag',
    'lean_dec_ref': f"dec_ref_fn {D} _o _t'1 _t'2 __884 _lean_internal_get_rc _lean_internal_sub_rc _lean_dec_ref_cold",
    'lean_to_ctor': f'to_ctor_fn {D} _o __884 __891',
    'lean_set_st_header': f'st_header_fn {D} _o _tag _other __884 _m_other _m_tag _lean_internal_set_rc',
    'lean_ctor_obj_cptr': f"obj_cptr_fn {D} _o _t'1 __884 __891 _m_objs _lean_to_ctor",
    'lean_ctor_set': f"ctor_set_fn {D} _o _i _v _t'1 __884 _lean_ctor_obj_cptr",
    'lean_ctor_get': f"ctor_get_fn {D} _o _i _t'1 __884 _lean_ctor_obj_cptr",
    'lean_ctor_get_uint32': f"get_scalar_fn {D} _o _offset _t'1 __884 _lean_ctor_obj_cptr tuint",
    'lean_ctor_set_uint32': f"set_scalar_fn {D} _o _offset _v _t'1 __884 _lean_ctor_obj_cptr tuint",
    'lean_box_uint32': (f"box_uint32_fn {D} _v _r _t'1 _t'2 __884 _lean_box _lean_alloc_ctor _lean_ctor_set_uint32 "
                        f"(SimplLocals.Sset_debug _r {O} (Etempvar _t'1 {O}))"),
    'lean_unbox_uint32': f"unbox_uint32_fn {D} _o _t'1 _t'2 __884 _lean_unbox _lean_ctor_get_uint32",
    'lean_io_result_is_ok': f"is_result_fn {D} _r _t'1 _lean_ptr_tag __884 0",
    'lean_io_result_is_error': f"is_result_fn {D} _r _t'1 _lean_ptr_tag __884 1",
    'lean_io_result_get_value': f"get_value_fn {D} _r _t'1 __884 _lean_ctor_get",
    'lean_alloc_small_object': (f"alloc_small_fn {D} _sz _t'1 _t'2 _t'3 _mem _o __884 _lean_align "
                                "_lean_alloc_small_object_core (SimplLocals.Sset_debug _sz tuint (Etempvar _t'1 tulong)) "
                                "(alloc_big _sz _t'3 _mem _o __884 _m_cs_sz _lean_inc_heartbeat _mi_malloc "
                                "_lean_internal_panic_out_of_memory "
                                "(SimplLocals.Sset_debug _mem (tptr tvoid) (Etempvar _t'3 (tptr tvoid))) "
                                f"(SimplLocals.Sset_debug _o {O} (Ecast (Etempvar _mem (tptr tvoid)) {O})))"),
    'lean_alloc_ctor_memory': (f"ctor_memory_fn {D} _sz _sz1 _r _end _t'1 _t'2 __884 _lean_align "
                               "_lean_alloc_small_object (SimplLocals.Sset_debug _sz1 tuint (Etempvar _t'1 tulong)) "
                               f"(SimplLocals.Sset_debug _r {O} (Etempvar _t'2 {O})) "
                               "(SimplLocals.Sset_debug _end (tptr tulong) (Ecast (Ebinop Cop.Oadd "
                               f"(Ecast (Etempvar _r {O}) (tptr tschar)) (Etempvar _sz1 tuint) (tptr tschar)) "
                               "(tptr tulong)))"),
    'lean_alloc_ctor': (f"alloc_ctor_fn {D} _tag _num_objs _scalar_sz _o _t'1 _t'2 _t'3 _t'4 __884 __891 "
                        "_lean_usize_mul_checked _lean_usize_add_checked _lean_alloc_ctor_memory _lean_set_st_header "
                        f"(SimplLocals.Sset_debug _o {O} (Etempvar _t'4 {O}))"),
    'lean_io_result_mk_ok': (f"mk_ok_fn {D} _a _r _t'1 __884 _lean_alloc_ctor _lean_ctor_set "
                             f"(SimplLocals.Sset_debug _r {O} (Etempvar _t'1 {O}))"),
}
# the unsigned arithmetic helpers with a contract (LeanRuntimeContracts.uint_functions,
# 79 names), one family: HelperArith.v's arith_fn at the width and operation of the name and at
# ccomp's identifiers (parameters _a1 _a2 of the arithmetic and the comparisons, _a _b of the
# bitwise operations and the shifts, _a of the unary ones; temporary _t'1 of the divisions; an
# identifier the body does not use is 1%positive)
ARITH_W = {'uint8': 'U8', 'uint16': 'U16', 'uint32': 'U32', 'uint64': 'U64', 'usize': 'Usize'}
ARITH_O = {'add': 'Aadd', 'sub': 'Asub', 'mul': 'Amul', 'div': 'Adiv', 'mod': 'Amod', 'land': 'Aand',
           'lor': 'Aor', 'xor': 'Axor', 'shift_left': 'Ashl', 'shift_right': 'Ashr', 'complement': 'Anot',
           'neg': 'Aneg', 'dec_eq': 'Aeq', 'dec_lt': 'Alt', 'dec_le': 'Ale', 'to_uint32': '(Ato U32)'}
ARITH_IDS = {'div': "_a1 _a2 _t'1", 'mod': "_a1 _a2 _t'1", 'land': '_a _b 1%positive',
             'lor': '_a _b 1%positive', 'xor': '_a _b 1%positive', 'shift_left': '_a _b 1%positive',
             'shift_right': '_a _b 1%positive', 'complement': '_a 1%positive 1%positive',
             'neg': '_a 1%positive 1%positive', 'to_uint32': '_a 1%positive 1%positive'}
for _w, _cw in ARITH_W.items():
    for _o, _co in ARITH_O.items():
        if _o == 'to_uint32' and _w == 'uint32':
            continue
        BODIES[f'lean_{_w}_{_o}'] = f"arith_fn {D} {_cw} {_co} {ARITH_IDS.get(_o, '_a1 _a2 1%positive')}"
# the helpers without a body theorem (none)
LEFT = []
# distinct helpers, occurrences, proved helpers, their occurrences, over helper_exports.sh's
# eight exports (ToneOf, ExitSeven, EmptyByte, WrapOf and the wrappers ToneOfWrap,
# ExitSevenWrap, WrapOfWrap and CallChainWrap: 20 helpers)
EXPECTED = (26, 168, 26, 168)


def write_arith(out, x, arith):
    """OUT/Arith<X>.v (--rows, a module with helpers of HelperArith.v's family): the theorem arith_export,
    HelperArith.arith_meets at each of them in the export after SimplLocals."""
    lemmas = []
    v = [f'(* Generated by audit/compcert/helper_exports.py --rows from Export{x}.v and Check{x}.v: do not edit. *)',
         'From compcert Require Import Coqlib Maps Errors AST Globalenvs Ctypes Clight Clightdefs SimplLocals.',
         'Require Import Bridge.Internalize Bridge.HelperCtor Bridge.HelperArith.',
         'Require Bridge.LeanRuntimeContracts.',
         f'Require Import HelperExports.HelperExports HelperExports.Export{x} HelperExports.Check{x}.', '']
    for h in arith:
        fam = BODIES[h].split(' ', 2)[2]
        w, o = re.match(r'(\S+) (\(Ato \S+\)|\S+) ', fam).groups()
        stmt = (f'exists fc f, LeanRuntimeContracts.uint_function_of (arith_name {w} {o}) = Some fc /\\\n'
                f'    found (globalenv tp) _{h} (Internal f) /\\\n'
                f'    body_meets function_entry2 (arith_out {w} {o} fc) f (globalenv tp)')
        lemmas.append((f'arith_export_{h}', stmt))
        v += [f'Lemma arith_export_{h}: forall tp, SimplLocals.transf_program prog = OK tp ->\n  {stmt}.',
              'Proof.',
              '  intros tp T. do 2 eexists. split; [reflexivity|]. split.',
              f'  - exact (found_simpl _ _ _ _ T export_{h} _{h} ltac:(found_src)).',
              f'  - apply (arith_meets _ _ (debug_ok_simpl _) {w} {o});',
              '      [reflexivity | cbv; repeat split; intro E; discriminate E].',
              'Qed.', '']
    v.append('(** [arith_meets] at the helpers of the family in the export: after SimplLocals each is an internal\n'
             '    function at its symbol that meets [arith_out] at its [uint_function_of] entry.  One program. *)')
    v.append('Theorem arith_export: forall tp, SimplLocals.transf_program prog = OK tp ->\n  '
             + ' /\\\n  '.join(f'({st})' for _, st in lemmas) + '.')
    term = f'({lemmas[-1][0]} tp T)'
    for name, _ in reversed(lemmas[:-1]):
        term = f'(conj ({name} tp T) {term})'
    v.append(f'Proof. intros tp T. exact {term}. Qed.')
    open(f'{out}/Arith{x}.v', 'w').write('\n'.join(v) + '\n')


def main():
    rows = sys.argv[1:2] == ['--rows']
    args = sys.argv[2:] if rows else sys.argv[1:]
    lean_h, out, mods = args[0], args[1], args[2:]
    inline = set(re.findall(r'^static inline [^(;]*?\b(lean_[A-Za-z0-9_]+)\(', open(lean_h).read(), re.M))
    seen, occ, proved_occ, bad = set(), 0, 0, []
    for x in mods:
        text = open(f'{out}/Export{x}.v').read()
        helpers = [h for h in re.findall(r'^Definition f_([A-Za-z0-9_]+) := \{\|', text, re.M) if h in inline]
        lemmas = []
        for h in helpers:
            seen.add(h)
            occ += 1
            if h in BODIES:
                proved_occ += 1
                lemmas.append((f'export_{h}', f'SimplLocals.transf_function f_{h} = OK ({BODIES[h]})'))
            elif h not in LEFT:
                bad.append(f'{x}: {h} has no body in HelperBodies.v, HelperAlloc.v or HelperArith.v and is not in LEFT')
        lemmas.append(('export_obj_layout', 'obj_layout (Clight.globalenv prog) __884 _m_rc _m_cs_sz _m_other _m_tag'))
        lemmas.append(('export_ctor_layout', 'ctor_layout (Clight.globalenv prog) __884 __891 _m_header _m_objs'))
        lemmas.append(('export_ctor_size', 'sizeof (Clight.globalenv prog) (Tstruct __891 noattr) = lean_ctor_object_size'))
        v = [f'(* Generated by audit/compcert/helper_exports.py from Export{x}.v: do not edit. *)',
             'From compcert Require Import Coqlib Maps Errors Integers AST Ctypes Clight Clightdefs SimplLocals.',
             'Require Import Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperAlloc Bridge.HelperArith.',
             f'Require Import HelperExports.Export{x}.', '',
             'Ltac export_eq := vm_compute; destruct (Compopts.debug tt); reflexivity.', '']
        for name, stmt in lemmas:
            v.append(f'Lemma {name}: {stmt}.')
            if name == 'export_obj_layout':
                v.append('Proof.\n  unfold obj_layout. change (genv_cenv (Clight.globalenv prog)) with (prog_comp_env prog).\n'
                         '  assert (M: option_map co_members ((prog_comp_env prog) ! __884) =\n'
                         '    Some (obj_members _m_rc _m_cs_sz _m_other _m_tag)) by (vm_compute; reflexivity).\n'
                         '  destruct ((prog_comp_env prog) ! __884) as [co|]; [|discriminate M].\n'
                         '  injection M as M. exists co. split; [reflexivity | exact M].\nQed.')
            elif name == 'export_ctor_layout':
                v.append('Proof.\n  unfold ctor_layout. change (genv_cenv (Clight.globalenv prog)) with (prog_comp_env prog).\n'
                         '  assert (S: option_map co_sizeof ((prog_comp_env prog) ! __884) = Some lean_object_size)\n'
                         '    by (vm_compute; reflexivity).\n'
                         '  assert (M: option_map co_members ((prog_comp_env prog) ! __891) =\n'
                         '    Some (Member_plain _m_header (Tstruct __884 noattr) ::\n'
                         '          Member_plain _m_objs (tarray (tobj __884) 0) :: nil)) by (vm_compute; reflexivity).\n'
                         '  destruct ((prog_comp_env prog) ! __884) as [co|]; [|discriminate S].\n'
                         '  destruct ((prog_comp_env prog) ! __891) as [cco|]; [|discriminate M].\n'
                         '  injection S as S. injection M as M. exists co, cco. auto.\nQed.')
            elif name == 'export_ctor_size':
                v.append('Proof.\n  change (genv_cenv (Clight.globalenv prog)) with (prog_comp_env prog).\n'
                         '  vm_compute. reflexivity.\nQed.')
            else:
                v.append('Proof. export_eq. Qed.')
        v.append('')
        v.append('Theorem helper_bodies:\n  ' + ' /\\\n  '.join(s for _, s in lemmas) + '.')
        term = lemmas[-1][0]
        for name, _ in reversed(lemmas[:-1]):
            term = f'(conj {name} {term})'
        v.append(f'Proof. exact {term}. Qed.')
        open(f'{out}/Check{x}.v', 'w').write('\n'.join(v) + '\n')
        arith = [h for h in helpers if BODIES.get(h, '').startswith('arith_fn ')]
        if rows and arith:
            write_arith(out, x, arith)
        n_p = sum(1 for h in helpers if h in BODIES)
        print(f'{x}: {len(helpers)} lean.h helpers, {n_p} with a body in HelperBodies.v, HelperAlloc.v or HelperArith.v, left: '
              + (' '.join(h for h in helpers if h not in BODIES) or '-'))
    got = (len(seen), occ, len(seen & set(BODIES)), proved_occ)
    print(f'total: {got[0]} distinct helpers, {got[1]} occurrences; {got[2]} with a body, {got[3]} occurrences')
    for b in bad:
        print('FAILED: ' + b)
    if not rows and got != EXPECTED:
        print(f'FAILED: the counts {got} differ from {EXPECTED}')
    if bad or (not rows and got != EXPECTED):
        sys.exit(1)


main()
