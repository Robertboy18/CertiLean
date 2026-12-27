/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CompCert4Lean.X86.Asm

/-!
# GNU assembler text of an x86-64 assembly program

`text p` prints the CompCert4Lean x86-64 assembly program `p` (`X86.Asm.program`) as one GNU
assembler file for a static ELF64 executable, the way CompCert's own `TargetPrinter` and
`Asmexpand` print and expand x86-64 code for ELF:
- each internal function is the symbol `S<id>`, `id` its identifier, with its instructions; the
  label `l` of the function `id` is `.L<id>_<l>`;
- `Pallocframe sz ofs_ra ofs_link` is `leaq -s(%rsp), %rsp`, `leaq s+8(%rsp), %rax` and
  `movq %rax, ofs_link(%rsp)` with `s` the size rounded up to 16, minus the 8 bytes of the return
  address that `call` pushes (`Asmexpand.sp_adjustment_elf64`); `Pfreeframe` is `leaq s(%rsp), %rsp`.
  The return address is the one on the hardware stack, not the slot `ofs_ra`;
- `Pjmptbl r tbl` jumps through a table of 32-bit offsets after the function, with `%rax` and
  `%rdx` as temporaries, which the semantics leaves undefined after the jump. The
  index is the unsigned low word. Address arithmetic here and in frame adjustments
  preserves the condition flags;
- `Pjcc2 c₁ c₂ l` jumps over a jump to `l` when `c₁` fails;
- the floating-point literals and the sign masks of `Pnegd`, `Pabsd`, `Pnegs` and `Pabss` are
  16-byte aligned constants in `.rodata`;
- an instruction at which the semantics is stuck (`Pbuiltin`, `Pnop`, `Pcfi_adjust` and the
  others after `Pbuiltin`) is `ud2`, a trap, and so is an external function: a run that reaches
  one ends with a signal, never with an exit status;
- a variable is its initial data in `.rodata` (read-only) or `.data`, 16-byte aligned, at least
  one byte;
- `_start` calls `prog_main` and ends with the system call `exit`. The exit status is the low byte
  of `%eax`, the result of `main`, exclusive or `statusMask`.

The text is not checked against the program: the printer is trusted, as CompCert's printer and
expansion are. An addressing mode with a symbol and a base or an index register is an absolute
32-bit address, as in CompCert's non-PIC code, so the executable is linked at a fixed address
below 2³¹ (`ld -static`); a symbol alone is addressed relative to `%rip`.
-/

namespace CertiLean.Native

open CompCert4Lean.X86.Asm
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

private abbrev Z := CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z

/-- The 64-bit name of an integer register. -/
def reg64 : ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx"
  | .RSI => "%rsi" | .RDI => "%rdi" | .RBP => "%rbp" | .RSP => "%rsp"
  | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"

/-- The 32-bit name of an integer register. -/
def reg32 : ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx"
  | .RSI => "%esi" | .RDI => "%edi" | .RBP => "%ebp" | .RSP => "%esp"
  | .R8 => "%r8d" | .R9 => "%r9d" | .R10 => "%r10d" | .R11 => "%r11d"
  | .R12 => "%r12d" | .R13 => "%r13d" | .R14 => "%r14d" | .R15 => "%r15d"

/-- The 16-bit name of an integer register. -/
def reg16 : ireg → String
  | .RAX => "%ax" | .RBX => "%bx" | .RCX => "%cx" | .RDX => "%dx"
  | .RSI => "%si" | .RDI => "%di" | .RBP => "%bp" | .RSP => "%sp"
  | .R8 => "%r8w" | .R9 => "%r9w" | .R10 => "%r10w" | .R11 => "%r11w"
  | .R12 => "%r12w" | .R13 => "%r13w" | .R14 => "%r14w" | .R15 => "%r15w"

/-- The 8-bit name of an integer register (its low byte). -/
def reg8 : ireg → String
  | .RAX => "%al" | .RBX => "%bl" | .RCX => "%cl" | .RDX => "%dl"
  | .RSI => "%sil" | .RDI => "%dil" | .RBP => "%bpl" | .RSP => "%spl"
  | .R8 => "%r8b" | .R9 => "%r9b" | .R10 => "%r10b" | .R11 => "%r11b"
  | .R12 => "%r12b" | .R13 => "%r13b" | .R14 => "%r14b" | .R15 => "%r15b"

/-- The name of a floating-point register. -/
def xmm (r : freg) : String :=
  "%xmm" ++ toString (match r with
    | .XMM0 => 0 | .XMM1 => 1 | .XMM2 => 2 | .XMM3 => 3 | .XMM4 => 4 | .XMM5 => 5
    | .XMM6 => 6 | .XMM7 => 7 | .XMM8 => 8 | .XMM9 => 9 | .XMM10 => 10 | .XMM11 => 11
    | .XMM12 => 12 | .XMM13 => 13 | .XMM14 => 14 | .XMM15 => 15)

/-- The suffix of a condition in `j<c>`, `set<c>` and `cmov<c>`. -/
def cond : testcond → String
  | .Cond_e => "e" | .Cond_ne => "ne" | .Cond_b => "b" | .Cond_be => "be"
  | .Cond_ae => "ae" | .Cond_a => "a" | .Cond_l => "l" | .Cond_le => "le"
  | .Cond_ge => "ge" | .Cond_g => "g" | .Cond_p => "p" | .Cond_np => "np"

/-- The negation of a condition. -/
def negate : testcond → testcond
  | .Cond_e => .Cond_ne | .Cond_ne => .Cond_e | .Cond_b => .Cond_ae | .Cond_ae => .Cond_b
  | .Cond_be => .Cond_a | .Cond_a => .Cond_be | .Cond_l => .Cond_ge | .Cond_ge => .Cond_l
  | .Cond_le => .Cond_g | .Cond_g => .Cond_le | .Cond_p => .Cond_np | .Cond_np => .Cond_p

/-- A Rocq integer in decimal. -/
def decimal (z : Z) : String := toString (intOfZ z)

/-- The symbol of a global identifier. -/
def symbol (id : ident) : String := s!"S{posToNat id}"

/-- A signed 32-bit immediate. -/
def imm (n : CompCert4Lean.Lib.Integers.int) : String :=
  "$" ++ decimal (CompCert4Lean.Lib.Integers.Int.signed n)

/-- A signed 64-bit immediate. -/
def imm64 (n : CompCert4Lean.Lib.Integers.int64) : String :=
  "$" ++ decimal (CompCert4Lean.Lib.Integers.Int64.signed n)

/-- An unsigned 32-bit count, of a shift or a rotation. -/
def count (n : CompCert4Lean.Lib.Integers.int) : String :=
  "$" ++ decimal (CompCert4Lean.Lib.Integers.Int.unsigned n)

/-- The memory operand of an addressing mode: `n(base, index, scale)`, `sym+n(%rip)` for a symbol
alone, and `sym+n(base, index, scale)`, an absolute 32-bit address, otherwise. -/
def address : addrmode → String
  | .Addrmode base index const =>
    let regs := match base, index with
      | none, none => ""
      | _, _ =>
        let b := (base.map reg64).getD ""
        let i := match index with
          | some (r, s) => s!", {reg64 r}, {decimal s}"
          | none => ""
        s!"({b}{i})"
    match const with
    | .inl n => decimal n ++ regs
    | .inr (id, ofs) =>
      let sym := s!"{symbol id}+{decimal (CompCert4Lean.Lib.Integers.Ptrofs.signed ofs)}"
      if regs.isEmpty then sym ++ "(%rip)" else sym ++ regs

/-- The state of the printer: the read-only constants so far, the number of the next constant or
jump table, and the jump tables of the current function. -/
structure State where
  /-- The lines of the constants of `.rodata`. -/
  constants : Array String := #[]
  /-- The number of the next constant or jump table. -/
  next : Nat := 0
  /-- The lines of the jump tables of the current function. -/
  tables : Array String := #[]

/-- The printer's monad. -/
abbrev PrintM := StateM State

/-- The label of a new 16-byte aligned constant with the directives `data`. -/
def constant (data : List String) : PrintM String := do
  let s ← get
  let label := s!".LC{s.next}"
  set { s with
    constants := s.constants ++ #["\t.balign 16", label ++ ":"] ++ data.toArray.map ("\t" ++ ·)
    next := s.next + 1 }
  return label

/-- The `Pallocframe` and `Pfreeframe` adjustment of `%rsp` for a frame of size `sz`: `sz` rounded
up to 16, minus the 8 bytes of the return address. -/
def adjustment (sz : Z) : Int :=
  let n := intOfZ sz
  (n + 15) / 16 * 16 - 8

/-- The lines of one instruction of the function `fn`, whose label `l` is `.L<fn>_<l>`. -/
def instruction (fn : Nat) (i : CompCert4Lean.X86.Asm.instruction) : PrintM (List String) := do
  let label (l : CompCert4Lean.X86.Asm.label) := s!".L{fn}_{posToNat l}"
  let op (s : String) : PrintM (List String) := pure ["\t" ++ s]
  let two (m a b : String) := op s!"{m}\t{a}, {b}"
  let one (m a : String) := op s!"{m}\t{a}"
  match i with
  | .Pmov_rr rd r1 => two "movq" (reg64 r1) (reg64 rd)
  | .Pmovl_ri rd n => two "movl" (imm n) (reg32 rd)
  | .Pmovq_ri rd n =>
    let v := intOfZ (CompCert4Lean.Lib.Integers.Int64.signed n)
    two (if -2147483648 ≤ v ∧ v < 2147483648 then "movq" else "movabsq") ("$" ++ toString v)
      (reg64 rd)
  | .Pmov_rs rd id => two "leaq" (symbol id ++ "(%rip)") (reg64 rd)
  | .Pmovl_rm rd a => two "movl" (address a) (reg32 rd)
  | .Pmovq_rm rd a => two "movq" (address a) (reg64 rd)
  | .Pmovl_mr a r1 => two "movl" (reg32 r1) (address a)
  | .Pmovq_mr a r1 => two "movq" (reg64 r1) (address a)
  | .Pmovsd_ff rd r1 => two "movapd" (xmm r1) (xmm rd)
  | .Pmovsd_fi rd n => do
    let c ← constant [s!".quad {decimal (CompCert4Lean.Lib.Integers.Int64.unsigned
      (CompCert4Lean.Lib.Floats.Float.to_bits n))}"]
    two "movsd" (c ++ "(%rip)") (xmm rd)
  | .Pmovsd_fm rd a => two "movsd" (address a) (xmm rd)
  | .Pmovsd_mf a r1 => two "movsd" (xmm r1) (address a)
  | .Pmovss_fi rd n => do
    let c ← constant [s!".long {decimal (CompCert4Lean.Lib.Integers.Int.unsigned
      (CompCert4Lean.Lib.Floats.Float32.to_bits n))}"]
    two "movss" (c ++ "(%rip)") (xmm rd)
  | .Pmovss_fm rd a => two "movss" (address a) (xmm rd)
  | .Pmovss_mf a r1 => two "movss" (xmm r1) (address a)
  | .Pfldl_m a => one "fldl" (address a)
  | .Pfstpl_m a => one "fstpl" (address a)
  | .Pflds_m a => one "flds" (address a)
  | .Pfstps_m a => one "fstps" (address a)
  | .Pmovb_mr a r1 => two "movb" (reg8 r1) (address a)
  | .Pmovw_mr a r1 => two "movw" (reg16 r1) (address a)
  | .Pmovzb_rr rd r1 => two "movzbl" (reg8 r1) (reg32 rd)
  | .Pmovzb_rm rd a => two "movzbl" (address a) (reg32 rd)
  | .Pmovsb_rr rd r1 => two "movsbl" (reg8 r1) (reg32 rd)
  | .Pmovsb_rm rd a => two "movsbl" (address a) (reg32 rd)
  | .Pmovzw_rr rd r1 => two "movzwl" (reg16 r1) (reg32 rd)
  | .Pmovzw_rm rd a => two "movzwl" (address a) (reg32 rd)
  | .Pmovsw_rr rd r1 => two "movswl" (reg16 r1) (reg32 rd)
  | .Pmovsw_rm rd a => two "movswl" (address a) (reg32 rd)
  | .Pmovzl_rr rd r1 => two "movl" (reg32 r1) (reg32 rd)
  | .Pmovsl_rr rd r1 => two "movslq" (reg32 r1) (reg64 rd)
  | .Pmovls_rr _ => pure []
  | .Pcvtsd2ss_ff rd r1 => two "cvtsd2ss" (xmm r1) (xmm rd)
  | .Pcvtss2sd_ff rd r1 => two "cvtss2sd" (xmm r1) (xmm rd)
  | .Pcvttsd2si_rf rd r1 => two "cvttsd2si" (xmm r1) (reg32 rd)
  | .Pcvtsi2sd_fr rd r1 => two "cvtsi2sdl" (reg32 r1) (xmm rd)
  | .Pcvttss2si_rf rd r1 => two "cvttss2si" (xmm r1) (reg32 rd)
  | .Pcvtsi2ss_fr rd r1 => two "cvtsi2ssl" (reg32 r1) (xmm rd)
  | .Pcvttsd2sl_rf rd r1 => two "cvttsd2siq" (xmm r1) (reg64 rd)
  | .Pcvtsl2sd_fr rd r1 => two "cvtsi2sdq" (reg64 r1) (xmm rd)
  | .Pcvttss2sl_rf rd r1 => two "cvttss2siq" (xmm r1) (reg64 rd)
  | .Pcvtsl2ss_fr rd r1 => two "cvtsi2ssq" (reg64 r1) (xmm rd)
  | .Pleal rd a => two "leal" (address a) (reg32 rd)
  | .Pleaq rd a => two "leaq" (address a) (reg64 rd)
  | .Pnegl rd => one "negl" (reg32 rd)
  | .Pnegq rd => one "negq" (reg64 rd)
  | .Paddl_ri rd n => two "addl" (imm n) (reg32 rd)
  | .Paddq_ri rd n => two "addq" (imm64 n) (reg64 rd)
  | .Psubl_rr rd r1 => two "subl" (reg32 r1) (reg32 rd)
  | .Psubq_rr rd r1 => two "subq" (reg64 r1) (reg64 rd)
  | .Pimull_rr rd r1 => two "imull" (reg32 r1) (reg32 rd)
  | .Pimulq_rr rd r1 => two "imulq" (reg64 r1) (reg64 rd)
  | .Pimull_ri rd n => two "imull" (imm n) (reg32 rd)
  | .Pimulq_ri rd n => two "imulq" (imm64 n) (reg64 rd)
  | .Pimull_r r1 => one "imull" (reg32 r1)
  | .Pimulq_r r1 => one "imulq" (reg64 r1)
  | .Pmull_r r1 => one "mull" (reg32 r1)
  | .Pmulq_r r1 => one "mulq" (reg64 r1)
  | .Pcltd => op "cltd"
  | .Pcqto => op "cqto"
  | .Pdivl r1 => one "divl" (reg32 r1)
  | .Pdivq r1 => one "divq" (reg64 r1)
  | .Pidivl r1 => one "idivl" (reg32 r1)
  | .Pidivq r1 => one "idivq" (reg64 r1)
  | .Pandl_rr rd r1 => two "andl" (reg32 r1) (reg32 rd)
  | .Pandq_rr rd r1 => two "andq" (reg64 r1) (reg64 rd)
  | .Pandl_ri rd n => two "andl" (imm n) (reg32 rd)
  | .Pandq_ri rd n => two "andq" (imm64 n) (reg64 rd)
  | .Porl_rr rd r1 => two "orl" (reg32 r1) (reg32 rd)
  | .Porq_rr rd r1 => two "orq" (reg64 r1) (reg64 rd)
  | .Porl_ri rd n => two "orl" (imm n) (reg32 rd)
  | .Porq_ri rd n => two "orq" (imm64 n) (reg64 rd)
  | .Pxorl_r rd => two "xorl" (reg32 rd) (reg32 rd)
  | .Pxorq_r rd => two "xorq" (reg64 rd) (reg64 rd)
  | .Pxorl_rr rd r1 => two "xorl" (reg32 r1) (reg32 rd)
  | .Pxorq_rr rd r1 => two "xorq" (reg64 r1) (reg64 rd)
  | .Pxorl_ri rd n => two "xorl" (imm n) (reg32 rd)
  | .Pxorq_ri rd n => two "xorq" (imm64 n) (reg64 rd)
  | .Pnotl rd => one "notl" (reg32 rd)
  | .Pnotq rd => one "notq" (reg64 rd)
  | .Psall_rcl rd => two "sall" "%cl" (reg32 rd)
  | .Psalq_rcl rd => two "salq" "%cl" (reg64 rd)
  | .Psall_ri rd n => two "sall" (count n) (reg32 rd)
  | .Psalq_ri rd n => two "salq" (count n) (reg64 rd)
  | .Pshrl_rcl rd => two "shrl" "%cl" (reg32 rd)
  | .Pshrq_rcl rd => two "shrq" "%cl" (reg64 rd)
  | .Pshrl_ri rd n => two "shrl" (count n) (reg32 rd)
  | .Pshrq_ri rd n => two "shrq" (count n) (reg64 rd)
  | .Psarl_rcl rd => two "sarl" "%cl" (reg32 rd)
  | .Psarq_rcl rd => two "sarq" "%cl" (reg64 rd)
  | .Psarl_ri rd n => two "sarl" (count n) (reg32 rd)
  | .Psarq_ri rd n => two "sarq" (count n) (reg64 rd)
  | .Pshld_ri rd r1 n => op s!"shldl\t{count n}, {reg32 r1}, {reg32 rd}"
  | .Prorl_ri rd n => two "rorl" (count n) (reg32 rd)
  | .Prorq_ri rd n => two "rorq" (count n) (reg64 rd)
  | .Pcmpl_rr r1 r2 => two "cmpl" (reg32 r2) (reg32 r1)
  | .Pcmpq_rr r1 r2 => two "cmpq" (reg64 r2) (reg64 r1)
  | .Pcmpl_ri r1 n => two "cmpl" (imm n) (reg32 r1)
  | .Pcmpq_ri r1 n => two "cmpq" (imm64 n) (reg64 r1)
  | .Ptestl_rr r1 r2 => two "testl" (reg32 r2) (reg32 r1)
  | .Ptestq_rr r1 r2 => two "testq" (reg64 r2) (reg64 r1)
  | .Ptestl_ri r1 n => two "testl" (imm n) (reg32 r1)
  | .Ptestq_ri r1 n => two "testq" (imm64 n) (reg64 r1)
  | .Pcmov c rd r1 => two ("cmov" ++ cond c) (reg64 r1) (reg64 rd)
  | .Psetcc c rd =>
    pure [s!"\tset{cond c}\t{reg8 rd}", s!"\tmovzbl\t{reg8 rd}, {reg32 rd}"]
  | .Paddd_ff rd r1 => two "addsd" (xmm r1) (xmm rd)
  | .Psubd_ff rd r1 => two "subsd" (xmm r1) (xmm rd)
  | .Pmuld_ff rd r1 => two "mulsd" (xmm r1) (xmm rd)
  | .Pdivd_ff rd r1 => two "divsd" (xmm r1) (xmm rd)
  | .Pnegd rd => do
    let c ← constant [".quad 0x8000000000000000", ".quad 0"]
    two "xorpd" (c ++ "(%rip)") (xmm rd)
  | .Pabsd rd => do
    let c ← constant [".quad 0x7FFFFFFFFFFFFFFF", ".quad 0xFFFFFFFFFFFFFFFF"]
    two "andpd" (c ++ "(%rip)") (xmm rd)
  | .Pcomisd_ff r1 r2 => two "comisd" (xmm r2) (xmm r1)
  | .Pxorpd_f rd => two "xorpd" (xmm rd) (xmm rd)
  | .Padds_ff rd r1 => two "addss" (xmm r1) (xmm rd)
  | .Psubs_ff rd r1 => two "subss" (xmm r1) (xmm rd)
  | .Pmuls_ff rd r1 => two "mulss" (xmm r1) (xmm rd)
  | .Pdivs_ff rd r1 => two "divss" (xmm r1) (xmm rd)
  | .Pnegs rd => do
    let c ← constant [".long 0x80000000", ".long 0", ".long 0", ".long 0"]
    two "xorps" (c ++ "(%rip)") (xmm rd)
  | .Pabss rd => do
    let c ← constant [".long 0x7FFFFFFF", ".long 0xFFFFFFFF", ".long 0xFFFFFFFF",
      ".long 0xFFFFFFFF"]
    two "andps" (c ++ "(%rip)") (xmm rd)
  | .Pcomiss_ff r1 r2 => two "comiss" (xmm r2) (xmm r1)
  | .Pxorps_f rd => two "xorps" (xmm rd) (xmm rd)
  | .Pmaxsd rd r1 => two "maxsd" (xmm r1) (xmm rd)
  | .Pminsd rd r1 => two "minsd" (xmm r1) (xmm rd)
  | .Pjmp_l l => one "jmp" (label l)
  | .Pjmp_s id _ => one "jmp" (symbol id)
  | .Pjmp_r r _ => one "jmp" ("*" ++ reg64 r)
  | .Pjcc c l => one ("j" ++ cond c) (label l)
  | .Pjcc2 c1 c2 l =>
    pure [s!"\tj{cond (negate c1)}\t1f", s!"\tj{cond c2}\t{label l}", "1:"]
  | .Pjmptbl r tbl => do
    let s ← get
    let t := s!".LT{s.next}"
    -- Read the source before overwriting either scratch register, including when r
    -- itself is RAX or RDX. A 32-bit move clears the high half of the index.
    set { s with
      next := s.next + 1
      tables := s.tables ++ #["\t.balign 4", t ++ ":"] ++
        (tbl.map fun l => s!"\t.long {label l} - {t}").toArray }
    pure [s!"\tmovl\t{reg32 r}, %edx", s!"\tleaq\t{t}(%rip), %rax",
      "\tmovslq\t(%rax, %rdx, 4), %rdx", "\tleaq\t(%rax, %rdx), %rax", "\tjmp\t*%rax"]
  | .Pcall_s id _ => one "call" (symbol id)
  | .Pcall_r r _ => one "call" ("*" ++ reg64 r)
  | .Pret => op "ret"
  | .Pmov_rm_a rd a => two "movq" (address a) (reg64 rd)
  | .Pmov_mr_a a r1 => two "movq" (reg64 r1) (address a)
  | .Pmovsd_fm_a rd a => two "movsd" (address a) (xmm rd)
  | .Pmovsd_mf_a a r1 => two "movsd" (xmm r1) (address a)
  | .Plabel l => pure [label l ++ ":"]
  | .Pallocframe sz _ ofs_link =>
    let s := adjustment sz
    pure [s!"\tleaq\t{-s}(%rsp), %rsp", s!"\tleaq\t{s + 8}(%rsp), %rax",
      s!"\tmovq\t%rax, {decimal (CompCert4Lean.Lib.Integers.Ptrofs.signed ofs_link)}(%rsp)"]
  | .Pfreeframe sz _ _ => op s!"leaq\t{adjustment sz}(%rsp), %rsp"
  | _ => op "ud2"

/-- The low `bits` bits of a word, in decimal. -/
def low (bits : Nat) (v : CompCert4Lean.Lib.Integers.int) : String :=
  toString ((intOfZ (CompCert4Lean.Lib.Integers.Int.unsigned v)).toNat % 2 ^ bits)

/-- The directive of one initial datum of a variable; empty for an empty space. -/
def datum : init_data → String
  | .Init_int8 v => s!"\t.byte {low 8 v}"
  | .Init_int16 v => s!"\t.short {low 16 v}"
  | .Init_int32 v => s!"\t.long {decimal (CompCert4Lean.Lib.Integers.Int.unsigned v)}"
  | .Init_int64 v => s!"\t.quad {decimal (CompCert4Lean.Lib.Integers.Int64.unsigned v)}"
  | .Init_float32 f => s!"\t.long {decimal (CompCert4Lean.Lib.Integers.Int.unsigned
      (CompCert4Lean.Lib.Floats.Float32.to_bits f))}"
  | .Init_float64 f => s!"\t.quad {decimal (CompCert4Lean.Lib.Integers.Int64.unsigned
      (CompCert4Lean.Lib.Floats.Float.to_bits f))}"
  | .Init_space n => if intOfZ n > 0 then s!"\t.space {decimal n}" else ""
  | .Init_addrof id ofs =>
    s!"\t.quad {symbol id}+{decimal (CompCert4Lean.Lib.Integers.Ptrofs.signed ofs)}"

/-- The lines of one global definition: a function, a trap for an external function, or a
variable. -/
def global (id : ident) : globdef fundef Unit → PrintM (Array String)
  | .Gfun (.Internal f) => do
    let fn := posToNat id
    modify ({ · with tables := #[] })
    let body ← f.fn_code.foldlM (fun acc i => return acc ++ (← instruction fn i).toArray) #[]
    let tables := (← get).tables
    return #["\t.text", "\t.balign 16", symbol id ++ ":"] ++ body ++ tables
  | .Gfun (.External _) => return #["\t.text", "\t.balign 16", symbol id ++ ":", "\tud2"]
  | .Gvar v =>
    let lines := (v.gvar_init.map datum).filter (!·.isEmpty) |>.toArray
    return #[if v.gvar_readonly then "\t.section .rodata" else "\t.data", "\t.balign 16",
      symbol id ++ ":"] ++ (if lines.isEmpty then #["\t.space 1"] else lines)

/-- The exit status of a program whose `main` returns `0`, the answer `false`: 40. With `1`, the
answer `true`, it is 41. A tool or a shell that fails usually ends with 1, 2, 126, 127 or 255, and a
process that the signal `n` ends gives `128 + n`, so none of these reads as an answer. -/
def statusMask : UInt32 := 40

/-- The GNU assembler text of the program `p`: `_start`, its global definitions, and the
read-only constants of its instructions. -/
def text (p : program) : String :=
  let (body, s) := (p.prog_defs.foldlM (fun acc (id, g) => return acc ++ (← global id g)) #[]).run {}
  let start := #["\t.text", "\t.globl _start", "_start:", s!"\tcall\t{symbol p.prog_main}",
    "\tmovl\t%eax, %edi", s!"\txorl\t${statusMask}, %edi", "\tmovl\t$60, %eax", "\tsyscall"]
  let constants := if s.constants.isEmpty then #[] else #["\t.section .rodata"] ++ s.constants
  "\n".intercalate (start ++ body ++ constants ++ #["\t.section .note.GNU-stack,\"\",@progbits", ""]).toList

end CertiLean.Native
