(**************************************************************************)
(*                                                                        *)
(*     SMTCoq                                                             *)
(*     Copyright (C) 2011 - 2021                                          *)
(*                                                                        *)
(*     See file "AUTHORS" for the list of authors                         *)
(*                                                                        *)
(*   This file is distributed under the terms of the CeCILL-C licence     *)
(*                                                                        *)
(**************************************************************************)


open Common
open SmtMisc
open CoqTerms
open SmtTrace
open SmtAtom
open SmtBtype
open SmtCertif
open Lexing

(* let debug = false *)


(******************************************************************************)
(* Given a cvc5 alethe trace build the corresponding certif and theorem             *)
(******************************************************************************)
(* exception Import_trace of int *)

(* let get_val = function
 *     Some a -> a
 *   | None -> assert false *)

(* For debugging certif processing : <add_scertif> <select> <occur> <alloc> *)
(* let print_certif c where=
 *   let r = ref c in
 *   let out_channel = open_out where in
 *   let fmt = Format.formatter_of_out_channel out_channel in
 *   let continue = ref true in
 *   while !continue do
 *     let kind = to_string (!r.kind) in
 *     let id = !r.id in
 *     let pos = match !r.pos with
 *       | None -> "None"
 *       | Some p -> string_of_int p in
 *     let used = !r.used in
 *     Format.fprintf fmt "id:%i kind:%s pos:%s used:%i value:" id kind pos used;
 *     begin match !r.value with
 *     | None -> Format.fprintf fmt "None"
 *     | Some l -> List.iter (fun f -> Form.to_smt Atom.to_smt fmt f;
 *                                     Format.fprintf fmt " ") l end;
 *     Format.fprintf fmt "\n";
 *     match !r.next with
 *     | None -> continue := false
 *     | Some n -> r := n
 *   done;
 *   Format.fprintf fmt "@."; close_out out_channel *)

let print_position lexbuf = 
  let pos = lexbuf.lex_curr_p in
  "Line "^(string_of_int pos.pos_lnum)^" Position "^(string_of_int (pos.pos_cnum - pos.pos_bol + 1))
 
let import_trace ra_quant rf_quant filename first lsmt =
  let chan = open_in filename in
  let lexbuf = Lexing.from_channel chan in
  try
    let cert = Parser.proof Lexer.token lexbuf in
    let cert' = VeritAst.preprocess_certif cert in
    try
      let cert_proc = VeritAst.process_certif cert' in
      let first_num = List.hd cert_proc in
      let confl_num = List.nth cert_proc ((List.length cert_proc) - 1) in
         close_in chan;
         let cfirstcl =
          try Syntax.get_clause first_num with
            | Syntax.Debug s -> raise (Syntax.Debug 
                ("| Cvc5.import_trace: fetching first certif step |"^s)) in
         let conflcl =
          try Syntax.get_clause confl_num with
            | Syntax.Debug s -> raise (Syntax.Debug
                ("| Cvc5.import_trace: fetching last certif step |"^s)) in
         let cfirst = ref cfirstcl in
         let confl = ref conflcl in
         let re_hash = Form.hash_hform (Atom.hash_hatom ra_quant) rf_quant in
         begin match first with
         | None -> ()
         | Some _ ->
            let init_index = Syntax.init_index lsmt re_hash in
            let cf, lr = order_roots init_index !cfirst in
            cfirst := cf;
            let to_add = Syntax.qf_to_add (List.tl lr) in
            let to_add =
              (match first, !cfirst.value with
               | Some (root, l), Some [fl] when init_index fl = 1 && not (Form.equal l (re_hash fl)) ->
                   let cfirst_value = !cfirst.value in
                   !cfirst.value <- root.value;
                   [Other (ImmFlatten (root, fl)), cfirst_value, !cfirst]
               | _ -> []) @ to_add in
         match to_add with
         | [] -> ()
         | _  -> confl := add_scertifs to_add !cfirst end;
         select !confl;
         occur !confl;
         (alloc !cfirst, !confl)
    with
    | Syntax.Debug s -> RocqInterface.raise_error "%s" ("Cvc5.import_trace (VeritSyntax.Debug)\nPosition: "^(print_position lexbuf)
        ^"\nMessage: "^s^"\nCertificate:\n"^(VeritAst.string_of_certif (cert'))^"\nHash Table:\n"^(Syntax.clauses_to_string))
    | Failure f -> RocqInterface.raise_error "%s" ("Cvc5.import_trace (Failure)\nPosition: "^(print_position lexbuf)^"\nMessage: "^f)
    | _ -> RocqInterface.raise_error "%s" ("Cvc5.import_trace\nPosition: "^(print_position lexbuf))
  with
  | Parser.Error -> RocqInterface.raise_error "%s" ("Cvc5.import_trace (VeritParser.Error)\nPosition: "^(print_position lexbuf))


let clear_all () =
  SmtTrace.clear ();
  SmtMaps.clear ();
  VeritAst.clear_sterms ();
  Syntax.clear ()


let import_all fsmt fproof =
  clear_all ();
  let fsmt = RocqInterface.resolve_file_path fsmt in
  let fproof = RocqInterface.resolve_file_path fproof in
  let rt = SmtBtype.create () in
  let ro = Op.create () in
  let ra = Syntax.ra in
  let rf = Syntax.rf in
  let ra_quant = Syntax.ra_quant in
  let rf_quant = Syntax.rf_quant in
  let roots = Smtlib2_genConstr.import_smtlib2 rt ro ra rf fsmt in
  let (max_id, confl) = import_trace ra_quant rf_quant fproof None [] in
  (rt, ro, ra, rf, roots, max_id, confl)


let parse_certif t_i t_func t_atom t_form root used_root trace fsmt fproof =
  SmtCommands.parse_certif t_i t_func t_atom t_form root used_root trace
    (import_all fsmt fproof)

let checker_debug fsmt fproof =
  SmtCommands.checker_debug (import_all fsmt fproof)

let theorem name fsmt fproof =
  SmtCommands.theorem name (import_all fsmt fproof)

let checker fsmt fproof =
  SmtCommands.checker (import_all fsmt fproof)



(******************************************************************************)
(** Given a Coq formula build the proof                                       *)
(******************************************************************************)

let export out_channel rt ro lsmt =
  (* Print multi-line comments
     CK: I wouldn't be surprised if we can do better *)
  let print_string_comment fmt s =
    let l = String.split_on_char '\n' s in
    List.iter (fun s' -> Format.fprintf fmt "; %s@." s') l
  in

  let fmt = Format.formatter_of_out_channel out_channel in
  Format.fprintf fmt "(set-logic UFLIA)@.";

  List.iter (fun (i,t) ->
    let bt = Tindex t in
    let s = Format.asprintf "%a" SmtBtype.to_smt_indexed t in
    SmtMaps.add_btype s bt;
    let ss = Format.asprintf "%a" SmtBtype.pp_indexed t in
    print_string_comment fmt ss;
    Format.fprintf fmt "(declare-sort %s 0)@." s
  ) (SmtBtype.to_list rt);

  List.iter (fun (i,dom,cod,op) ->
    let s = Format.asprintf "%a" SmtAtom.to_smt_in i in
    SmtMaps.add_fun s op;
    let ss = Format.asprintf "%a" SmtAtom.pp_indexed op in
    print_string_comment fmt ss;
    Format.fprintf fmt "(declare-fun %s (" s;
    let is_first = ref true in
    Array.iter (fun t -> if !is_first then is_first := false else Format.fprintf fmt " "; SmtBtype.to_smt fmt t) dom;
    Format.fprintf fmt ") ";
    SmtBtype.to_smt fmt cod;
    Format.fprintf fmt ")@."
  ) (Op.to_list ro);

  let print_assert c u =
    let c =
      let l = String.length c in
      if l > 7 && String.equal (String.sub c 0 7) "SMTCoq_" then
        String.sub c 7 (l-7)
      else
        c
    in
    print_string_comment fmt c;
    Format.fprintf fmt "(assert %a)\n" (fun f -> Form.to_smt f) u
  in
  List.iter (fun (c, u) -> print_assert c u) lsmt;

  Format.fprintf fmt "(check-sat)\n(exit)@."

exception Unknown

let cvc5_warning = RocqInterface.raise_warning ~name:"cvc5-warning"
    Pp.(fun w -> str "cvc5 outputted the warning:" ++ spc() ++ str w)

let call_cvc5 _ _ rt ro ra_quant rf_quant first lsmt =
  let (filename, outchan) = Filename.open_temp_file "cvc5_coq" ".smt2" in
  export outchan rt ro lsmt;
  close_out outchan;
  let logfilename = Filename.chop_extension filename ^ ".vtlog" in
  let wname, woc = Filename.open_temp_file "warnings_cvc5" ".log" in
  close_out woc;
  (* Only keep the proof: drop the answer and the parentheses around it *)
  let command = "cvc5 --dump-proofs --proof-prune-input --proof-format-mode=alethe --simplification=none --dag-thres=0 --lang=smt2 --proof-granularity=dsl-rewrite " ^ filename ^ " | sed -e '/^unsat$/d' -e '/^($/d' -e '/^)$/d' > " ^ logfilename ^ " 2> " ^ wname in
  RocqInterface.raise_debug "%s" command;
  let t0 = Sys.time () in
  let exit_code = Sys.command command in
  let t1 = Sys.time () in
  RocqInterface.raise_debug "cvc5 = %.5f" (t1 -. t0);

  let win = open_in wname in

  let raise_warnings_errors () =
    try
      while true do
        let l = input_line win in
        let n = String.length l in
        if l = "warning : proof_done: status is still open" then
          raise Unknown
        else if l = "Invalid memory reference" then
          cvc5_warning l
        else if n >= 7 && String.sub l 0 7 = "warning" then
          cvc5_warning (String.sub l 7 (n-7))
        else if n >= 8 && String.sub l 0 8 = "error : " then
          RocqInterface.raise_error "%s" ("cvc5 failed with the error: " ^ (String.sub l 8 (n-8)))
        else
          RocqInterface.raise_error "%s" ("cvc5 failed with the error: " ^ l)
      done
    with End_of_file -> () in

  try
    if exit_code <> 0 then cvc5_warning ("Cvc5.call_cvc5: command " ^ command ^ " exited with code " ^ string_of_int exit_code);
    raise_warnings_errors ();
    let res = import_trace ra_quant rf_quant logfilename (Some first) (List.map snd lsmt) in
    close_in win; Sys.remove wname; res
  with x -> close_in win; Sys.remove wname;
            match x with
            | Unknown -> RocqInterface.raise_error "%s" "cvc5 returns 'unknown'"
            | Syntax.Sat -> RocqInterface.raise_error "%s" "cvc5 found a counter-example"
            | _ -> raise x

let cvc5_logic =
  SL.of_list [LUF; LLia]

let tactic_gen vm_cast lcpl lcepl =
  (* Transform the tuple of lemmas given by the user into a list *)
  let lcpl =
    let lcpl = EConstr.Unsafe.to_constr lcpl in
    let lcpl = CoqTerms.option_of_constr_option lcpl in
    match lcpl with
      | Some lcpl -> CoqTerms.list_of_constr_tuple lcpl
      | None -> []
  in

  (* Core tactic *)
  clear_all ();
  let rt = SmtBtype.create () in
  let ro = Op.create () in
  let ra = Syntax.ra in
  let rf = Syntax.rf in
  let ra_quant = Syntax.ra_quant in
  let rf_quant = Syntax.rf_quant in
  SmtCommands.tactic 0 call_cvc5 cvc5_logic rt ro ra rf ra_quant rf_quant vm_cast lcpl lcepl
let tactic = tactic_gen vm_cast_true
let tactic_no_check = tactic_gen (fun _ -> vm_cast_true_no_check)
