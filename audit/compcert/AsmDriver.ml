(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Compile the program of a run file with CompCert 3.18's extracted back
   end and print its x86-64 assembly (the extracted driver).

     COMPCERT_CONFIG=<tree>/compcert.ini lean_codegen_asm_driver OUT.s

   audit/compcert/binary.sh builds and runs this program. The program value is
   ProgramValue.program, which binary.sh defines as the extraction
   (audit/compcert/ProgramExtraction.v) of the program of the run's Asm
   theorem, LeanCodegenRun.leancodegen_run_program (leancodegen_asm_terminates). The
   compilation is that of
   compile_c_file in CompCert's driver/Driver.ml from the Clight program on:

     Compiler.apply_partial (Compiler.transf_clight_program p)
       Asmexpand.expand_program

   followed by PrintAsm.print_program. The options are ccomp's defaults
   (driver/Clflags.ml); Frontend.init and DebugInit.init run first, as in
   ccomp's main.

   The identifiers of p are LeanCodegen's (LP64ClightContext.sourceIdentifier):
   xO above 21 bits per character. Before compiling, each global identifier
   is registered as C2C registers the globals of a C file: its name goes
   into Camlcoq's atom tables, and a defined function or variable gets a
   C2C.decl_atom entry
   (default storage, defined, and for a variable the size and alignment of its
   type and a data or read-only section). External functions get no entry, as
   with C2C's extern declarations, which are not defined either. Three
   identifiers are printed under other names:
   - prog_main, the zero-parameter entry lean_codegen_process_entry, is
     printed as main, so that the C start code calls it with no argument it
     reads and exits with its int result, which is how Asm.semantics starts and
     ends a program;
   - the generated two-parameter main is printed as lean_codegen_main;
   - the internal lean_run_main that wrap_run_main defines is printed as
     lean_codegen_run_main, so that it does not clash with the runtime's
     lean_run_main.
   The driver fails if two globals would get the same name. *)

open Camlcoq

let decode_source_identifier = function
  | BinNums.Coq_xO encoded ->
      let rec take_bits remaining value = function
        | identifier when remaining = 0 -> Some (value, identifier)
        | BinNums.Coq_xI rest -> take_bits (remaining - 1) (2 * value + 1) rest
        | BinNums.Coq_xO rest -> take_bits (remaining - 1) (2 * value) rest
        | BinNums.Coq_xH -> None
      in
      let rec decode characters = function
        | BinNums.Coq_xH -> Some (String.of_seq (List.to_seq characters))
        | encoded ->
            (match take_bits 21 0 encoded with
             | Some (character, rest) when character <= 255 ->
                 decode (Char.chr character :: characters) rest
             | Some _ | None -> None)
      in
      decode [] encoded
  | BinNums.Coq_xI _ | BinNums.Coq_xH -> None

let fail message =
  prerr_endline ("lean_codegen_asm_driver: " ^ message);
  exit 2

let renamed = [ ("main", "lean_codegen_main"); ("lean_run_main", "lean_codegen_run_main") ]

let symbol_name (p : Clight.program) id =
  if id = p.Ctypes.prog_main then "main"
  else
    match decode_source_identifier id with
    | Some name -> (try List.assoc name renamed with Not_found -> name)
    | None -> fail "a global identifier is not in LeanCodegen's encoding"

let info ~sections ~size ~alignment =
  { C2C.a_storage = C.Storage_default;
    a_defined = true;
    a_size = size;
    a_alignment = alignment;
    a_sections = sections;
    a_access = Sections.Access_default;
    a_inline = C2C.No_specifier;
    a_literal = C2C.No_literal;
    a_loc = Cutil.no_loc }

let initialized (v : 'v AST.globvar) =
  if List.exists (function AST.Init_addrof _ -> true | _ -> false) v.AST.gvar_init
  then Sections.Init_reloc
  else Sections.Init

let register (p : Clight.program) =
  let names = Hashtbl.create 97 in
  let largest = ref BinNums.Coq_xH in
  List.iter
    (fun (id, def) ->
      let name = symbol_name p id in
      if Hashtbl.mem names name then fail ("two globals named " ^ name);
      Hashtbl.add names name ();
      Hashtbl.add atom_of_string name id;
      Hashtbl.add string_of_atom id name;
      if P.gt id !largest then largest := id;
      match def with
      | AST.Gfun (Ctypes.Internal _) ->
          Hashtbl.add C2C.decl_atom id (info ~sections:[] ~size:None ~alignment:None)
      | AST.Gfun (Ctypes.External _) -> ()
      | AST.Gvar v ->
          let ce = p.Ctypes.prog_comp_env in
          let section =
            if v.AST.gvar_readonly && not v.AST.gvar_volatile
            then Sections.Section_const (initialized v)
            else Sections.Section_data (initialized v) in
          Hashtbl.add C2C.decl_atom id
            (info ~sections:[section]
               ~size:(Some (Z.to_int64 (Ctypes.sizeof ce v.AST.gvar_info)))
               ~alignment:(Some (Z.to_int (Ctypes.alignof ce v.AST.gvar_info)))))
    p.Ctypes.prog_defs;
  (* Atoms that the back end interns later are numbered after every
     identifier of the program. *)
  next_atom := BinPos.Pos.succ !largest;
  Hashtbl.length names

let message_text = function
  | Errors.MSG s -> s
  | Errors.CTX id | Errors.POS id -> extern_atom id

let () =
  let output =
    match Sys.argv with
    | [| _; output |] -> output
    | _ -> fail "usage: lean_codegen_asm_driver OUT.s" in
  Frontend.init ();
  DebugInit.init ();
  let p = ProgramValue.program in
  let globals = register p in
  match Compiler.apply_partial (Compiler.transf_clight_program p) Asmexpand.expand_program with
  | Errors.Error msg -> fail (String.concat "" (List.map message_text msg))
  | Errors.OK asm ->
      let oc = open_out output in
      PrintAsm.print_program oc asm;
      close_out oc;
      Printf.printf "compiled %d globals of %s to %s\n" globals ProgramValue.name output
