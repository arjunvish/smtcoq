open SmtBtype
open SmtAtom
open SmtForm
open VeritSyntax



(* AST: a certificate is a list of steps *)

type typ = 
  | Int
  | Bool
  | Unintr of string

type term =
  | True
  | False
  | Not of term
  | And of term list
  | Or of term list
  | Imp of term list
  | Xor of term list
  | Ite of term list
  | Forall of (string * typ) list * term
  | Eq of term * term
  | Dist of term list
  | App of string * (term list)
  | Var of string
  | STerm of string (* Shared term *)
  | NTerm of string * term (* Named term *)
  (* | Let of (string * term) list * term *)
  | Int of int (* change to bigint *)
  | Lt of term * term
  | Leq of term * term
  | Gt of term * term
  | Geq of term * term
  | UMinus of term
  | Plus of term * term
  | Minus of term * term
  | Mult of term * term

type clause = term list
type id = string
type params = id list
type args = string list
type rule = 
  | AssumeAST
  | TrueAST
  | FalsAST
  | NotnotAST
  | ThresoAST
  | ResoAST
  | TautAST
  | ReflAST
  | TransAST
  | CongAST
  | AndintroAST
  | EqreAST
  | EqtrAST
  | EqcoAST
  | EqcpAST
  | AndAST
  | NorAST
  | OrAST
  | NandAST
  | Xor1AST
  | Xor2AST
  | Nxor1AST
  | Nxor2AST
  | ImpAST
  | Nimp1AST
  | Nimp2AST
  | Equ1AST
  | Equ2AST
  | Nequ1AST
  | Nequ2AST
  | AndpAST
  | AndnAST
  | OrpAST
  | OrnAST
  | Xorp1AST
  | Xorp2AST
  | Xorn1AST
  | Xorn2AST
  | ImppAST
  | Impn1AST
  | Impn2AST
  | Equp1AST
  | Equp2AST
  | Equn1AST
  | Equn2AST
  | Ite1AST
  | Ite2AST
  | Itep1AST
  | Itep2AST
  | Iten1AST
  | Iten2AST
  | Nite1AST
  | Nite2AST
  | ConndefAST
  | AndsimpAST
  | OrsimpAST
  | NotsimpAST
  | ImpsimpAST
  | EqsimpAST
  | BoolsimpAST
  | AcisimpAST
  | ItesimpAST
  | EqualsimpAST
  | DistelimAST
  | LageAST
  | LiageAST
  | LataAST
  | LadeAST
  | DivsimpAST
  | ProdsimpAST
  | UminussimpAST
  | MinussimpAST
  | SumsimpAST
  | CompsimpAST
  | LarweqAST
  | ArithpolynormAST
  | LiaRewriteAST
  | LamulposAST
  | LamulnegAST
  | BindAST
  | FinsAST
  | QcnfAST
  | AnchorAST
  | AllsimpAST
  | RarerewriteAST
  | BfunElimAST
  | IteIntroAST
  | SameAST
  | ContAST
  | HoleAST
  | WeakenAST
  | FlattenAST
  | DischargeAST
  | SubproofAST of certif
and step = id * rule * clause * params * args
and certif = step list

let mk_cl (ts : term list) : clause = ts
let mk_step (s : (id * rule * clause * params * args)) : step = s
let mk_cert (c : step list) : certif = c

let get_id (s : step) : id =
  match s with
  | (i, _, _, _, _) -> i

(* Return the step corresponding to the id from a certif *)
let rec get_step (i : id) (c : certif) : step option =
  match c with
  | (i', SubproofAST subcl, cl, p, a) :: tl -> 
      (match (get_step i subcl) with
       | Some x -> Some x 
       | None -> get_step i tl)
  | (i', r, c, p, a) :: t -> if i = i' then Some  (i', r, c, p, a) else get_step i t
  | [] -> None

(* Return the clause corresponding to the id from a certif *)
let get_cl (i : id) (c : certif) : clause option = 
  match (get_step i c) with
  | Some (_, _, c, _, _) -> Some c
  | None -> None

(* We will use an option type that can pass a string to print in 
   the none case
type 'a optstring =
  | Some of 'a
  | None of string

let bind o f s =
  match o with
  | Some x -> f x
  | None s' -> None (s^s')

let ( >>= ) o f s = bind o f s

(* Return the clause corresponding to the id from a certif *)
let rec get_cl (i : id) (c : certif) : clause optstring = 
  match c with
  | (i', r, c, p, a) :: t -> if i = i' then Some c else get_cl i t
  | [] -> None ("|get_cl: couldn't find "^i^"|")*)



(* List Utilities *)

(* findi x l finds the index of x in l
   Note that it checks for syntactic equality of terms, not modulo
   alpha renaming *)
let findi (p : 'a -> bool) (l : 'a list) : int = 
  let rec findi' (p : 'a -> bool) (l : 'a list) (n : int) : int = 
    match l with
    | h :: t -> if p h then n else findi' p t (n+1)
    | [] -> raise (Debug ("| findi: element not found |")) in
  findi' p l 0

(* Remove all occurrences of x from l *)
let rec remove (x : 'a) (l : 'a list) =
  match l with
  | h :: t -> if h = x then remove x t else h :: (remove x t)
  | [] -> []

(* Replace all occurrences of x by y in l *)
let rec replace x y l =
  match l with
  | h :: t -> if h = x then y :: replace x y t else h :: (replace x y t)
  | [] -> []

(* Returns the list without duplicates in terms of the specified predicate *)
let rec to_uniq (eq : 'a -> 'a -> bool) (l : 'a list) : 'a list =
  match l with
  | h :: t -> if List.exists (eq h) t then to_uniq eq t else h :: to_uniq eq t
  | [] -> []



(* Store shared terms *)
let sterms : (string, term) Hashtbl.t = Hashtbl.create 17
let get_sterm s =
  try Hashtbl.find sterms s
  with 
  | Not_found -> raise (Debug 
      ("| get_sterm : can't find "^s^" |"))
let add_sterm s t = Hashtbl.add sterms s t
let clear_sterms () = Hashtbl.clear sterms



(* Convert an AST to a list of clauses (SMTCoq's internal representation) *)

let process_typ (t : typ) : SmtBtype.btype =
  match t with
  | Int -> TZ
  | Bool -> Tbool
  | Unintr _ -> assert false (* needs to be updated *)

let rec process_vars (vs : (string * typ) list) : (string * SmtBtype.btype) list = 
  match vs with
  | (s, t) :: tl -> let t' = process_typ t in
                    add_qvar s t'; (s, t') :: process_vars tl
  | [] -> []

let rec process_term (x: bool * SmtAtom.Form.atom_form_lit) : SmtAtom.Form.t =
  try (Form.lit_of_atom_form_lit rf x) with
  | Form.NotWellTyped frm -> raise (Debug ("| process_term: formula "^
                        (Form.pform_to_string frm)^" is not well-typed |"))

(* term |-> bool * SmtAtom.Form.atom_form_lit |-> SmtAtom.Form.t *)

and process_term_aux (t : term) : bool * SmtAtom.Form.atom_form_lit (* option *) =
  let process (t : term) : (bool * SmtAtom.Form.t) =
    let decl, t' = process_term_aux t in
    let t'' = process_term (decl, t') in
    decl, t''
  in match t with
  | True -> true, Form.Form Form.pform_true
  | False -> true, Form.Form Form.pform_false
  | Not t -> let decl, t' = process t in 
             decl, Form.Lit (Form.neg t')
  | And ts -> apply_dec (fun x -> Form.Form (Fapp (Fand, Array.of_list x)))
              (list_dec (List.map process ts))
  | Or ts ->  apply_dec (fun x -> Form.Form (Fapp (For, Array.of_list x)))
              (list_dec (List.map process ts))
  | Imp ts -> apply_dec (fun x -> Form.Form (Fapp (Fimp, Array.of_list x)))
              (list_dec (List.map process ts))
  | Xor ts -> apply_dec (fun x -> Form.Form (Fapp (Fxor, Array.of_list x)))
              (list_dec (List.map process ts))
  | Ite [c;a;b] ->
      (* a non-Boolean ite (over an array/enum/uninterpreted value) has no Fite (Boolean 
         formula connective) representation,it needs the term-level Atom.mk_ite instead.
         Anything else falls back to the pre-existing Fite path unchanged. *)
      let (dc, ac) = process_term_aux c in
      let (da, aa) = process_term_aux a in
      let (db, ab) = process_term_aux b in
      let fite_fallback () =
        dc && da && db,
        Form.Form (Fapp (Fite, [|process_term (dc, ac); process_term (da, aa);
                                  process_term (db, ab)|])) in
      (match aa, ab with
       | Form.Atom ha, Form.Atom hb
         when (match Atom.type_of ha with SmtBtype.Tbool -> false | _ -> true)
              && SmtBtype.HashedBtype.equal (Atom.type_of ha) (Atom.type_of hb) ->
         (match ac with
          | Form.Atom hc ->
            let decl = dc && da && db in
            decl, Form.Atom (Atom.mk_ite ra ~declare:decl (Atom.type_of ha) hc ha hb)
          | _ -> fite_fallback ())
       | _, _ -> fite_fallback ())
  | Ite ts -> apply_dec (fun x -> Form.Form (Fapp (Fite, Array.of_list x)))
              (list_dec (List.map process ts))
  | Forall (vs, t) -> let vs' = process_vars vs in
                      let decl, t' = process t in
                      clear_qvar ();
                      false, Form.Form (Fapp (Fforall vs', [|t'|]))
  | Eq (t1, t2) -> 
      (match (process_term_aux t1), (process_term_aux t2) with 
      | (decl1, Form.Atom h1), (decl2, Form.Atom h2) when (match Atom.type_of h1 with 
                                                           | SmtBtype.Tbool -> false 
                                                           | _ -> true)
            -> let decl = decl1 && decl2 in decl, Form.Atom (Atom.mk_eq_sym ra ~declare:decl 
                                         (Atom.type_of h1) h1 h2) 
      | (decl1, t1), (decl2, t2) -> 
               decl1 && decl2, Form.Form (Fapp (Fiff, 
                                    [|Form.lit_of_atom_form_lit rf (decl1, t1); 
                                      Form.lit_of_atom_form_lit rf (decl2, t2)|])))
  | Dist ts -> let ts' = List.map process_term_aux ts in
               let args = List.map (fun x -> match x with
                           | decl, Form.Atom h -> (decl, h)
                           | _ -> assert false) ts' in
               let dl, l = list_dec args in
               let arr = Array.of_list l in
               dl, Form.Atom (Atom.mk_distinct ra ~declare:dl (Atom.type_of arr.(0)) arr)
  | App (f, ts) -> let ts' = List.map process_term_aux ts in
                   let args = List.map (fun x -> match x with
                               | decl, Form.Atom h -> (decl, h)
                               | _ -> assert false) ts' in
      (match find_opt_qvar f with
      | Some bt -> let op = dummy_indexed_op (Rel_name f) [||] bt in
                   false, Form.Atom (Atom.get ~declare:false ra (Aapp (op, Array.of_list (snd (list_dec args))))) 
      | None ->    let dl, l = list_dec args in 
                   dl, Form.Atom (Atom.get ra ~declare:dl (Aapp (SmtMaps.get_fun f, Array.of_list l))))
  | Var s -> (match find_opt_qvar s with
             | Some bt   -> false, 
                Form.Atom (Atom.get ~declare:false ra (Aapp (dummy_indexed_op (Rel_name s) [||] bt, [||])))
             | None      -> true, Form.Atom (Atom.get ra (Aapp (SmtMaps.get_fun s, [||]))))
  | STerm s ->
      (* s has either been processed and stored in the solver hashtable, 
         or it has to be fetched first from the sterms hashtable, processed,
         stored in the solver hashtable and then returned *)
      (try get_solver s with
       | Debug _ -> let t' = (try get_sterm s with
                              | Debug d -> raise (Debug 
                                ("| process_term_aux: can't find "^s^" |"^d))) in
                    let t'' = process_term_aux t' in
                              add_solver s t''; t'')
  | NTerm (s, t) -> let t' = process_term_aux t in
                    add_solver s t'; t'
  (* | Let _ -> raise (Debug ("| process_term_aux: lets should have been eliminated by this point |")) *)
  | Int i -> true, Form.Atom (Atom.hatom_Z_of_int ra i)
  | Lt (x,y) -> let x' = process_term_aux x in
                let y' = process_term_aux y in 
                apply_bdec_atom (Atom.mk_lt ra) x' y'
  | Leq (x,y) -> let x' = process_term_aux x in
                 let y' = process_term_aux y in 
                 apply_bdec_atom (Atom.mk_le ra) x' y'
  | Gt (x,y) -> let x' = process_term_aux x in
                let y' = process_term_aux y in 
                apply_bdec_atom (Atom.mk_gt ra) x' y'
  | Geq (x,y) -> let x' = process_term_aux x in
                 let y' = process_term_aux y in 
                 apply_bdec_atom (Atom.mk_ge ra) x' y'
  | UMinus t -> let t' = process_term_aux t in
                apply_dec_atom (fun ?declare:d a -> Atom.mk_neg ra a) t'
  | Plus (x,y) -> let x' = process_term_aux x in
                  let y' = process_term_aux y in 
                  apply_bdec_atom (Atom.mk_plus ra) x' y'
  | Minus (x,y) -> let x' = process_term_aux x in
                   let y' = process_term_aux y in
                   apply_bdec_atom (Atom.mk_minus ra) x' y'
  | Mult (x,y) -> let x' = process_term_aux x in
                  let y' = process_term_aux y in
                  apply_bdec_atom (Atom.mk_mult ra) x' y'

let process_cl (c : clause) : SmtAtom.Form.t list =
  List.map (fun x -> try process_term (process_term_aux x) with
                     | Form.NotWellTyped frm -> raise (Debug ("| process_cl: formula "^
                        (Form.pform_to_string frm)^" is not well-typed |"))) c

let process_rule (r: rule) : VeritSyntax.typ =
  match r with
  | AssumeAST -> Assume
  | TrueAST -> True
  | FalsAST -> Fals
  | NotnotAST -> raise (Debug ("| process_rule: notnot should be eliminated|"))
  | ThresoAST -> Threso
  | ResoAST -> Reso
  | TautAST -> Taut
  | ReflAST -> Refl
  | TransAST -> raise (Debug ("| process_rule: trans should be eliminated|"))
  | CongAST -> raise (Debug ("| process_rule: cong should be eliminated|"))
  | AndintroAST -> raise (Debug ("| process_rule: and_intro should be eliminated|"))
  | EqreAST -> Eqre
  | EqtrAST -> Eqtr
  | EqcoAST -> Eqco
  | EqcpAST -> Eqcp
  | AndAST -> And
  | NorAST -> Nor
  | OrAST -> Or
  | NandAST -> Nand
  | Xor1AST -> Xor1 
  | Xor2AST -> Xor2
  | Nxor1AST -> Nxor1 
  | Nxor2AST -> Nxor2
  | ImpAST -> Imp
  | Nimp1AST -> Nimp1
  | Nimp2AST -> Nimp2
  | Equ1AST -> Equ1
  | Equ2AST -> Equ2
  | Nequ1AST -> Nequ1
  | Nequ2AST -> Nequ2
  | AndpAST -> Andp
  | AndnAST -> Andn
  | OrpAST -> Orp
  | OrnAST -> Orn
  | Xorp1AST -> Xorp1
  | Xorp2AST -> Xorp2
  | Xorn1AST -> Xorn1
  | Xorn2AST -> Xorn2
  | ImppAST -> Impp
  | Impn1AST -> Impn1
  | Impn2AST -> Impn2
  | Equp1AST -> Equp1
  | Equp2AST -> Equp2
  | Equn1AST -> Equn1
  | Equn2AST -> Equn2
  | Ite1AST -> Ite1
  | Ite2AST -> Ite2
  | Itep1AST -> Itep1
  | Itep2AST -> Itep2
  | Iten1AST -> Iten1
  | Iten2AST -> Iten2
  | Nite1AST -> Nite1
  | Nite2AST -> Nite2
  | ConndefAST -> raise (Debug ("| process_rule: connective_def should be eliminated|"))
  | AndsimpAST -> raise (Debug ("| process_rule: and_simplify should be eliminated|"))
  | OrsimpAST -> raise (Debug ("| process_rule: or_simplify should be eliminated|"))
  | NotsimpAST -> raise (Debug ("| process_rule: not_simplify should be eliminated|"))
  | ImpsimpAST -> raise (Debug ("| process_rule: implies_simplify should be eliminated|"))
  | EqsimpAST -> raise (Debug ("| process_rule: equiv_simplify should be eliminated|"))
  | BoolsimpAST -> raise (Debug ("| process_rule: bool_simplify should be eliminated|"))
  | AcisimpAST -> raise (Debug ("| process_rule: aci_simp should be eliminated|"))
  | ItesimpAST -> raise (Debug ("| process_rule: ite_simplify should be eliminated|"))
  | EqualsimpAST -> raise (Debug ("| process_rule: equal_simplify should be eliminated|"))
  | DistelimAST -> Distelim
  | LageAST -> Lage
  | LiageAST -> Liage
  | LataAST -> Lata
  | LadeAST -> Lade
  | DivsimpAST -> Divsimp
  | ProdsimpAST -> Prodsimp
  | UminussimpAST -> Uminussimp
  | MinussimpAST -> Minussimp
  | SumsimpAST -> Sumsimp
  | CompsimpAST -> Compsimp
  | LarweqAST -> Larweq
  | ArithpolynormAST -> Arithpolynorm
  | LiaRewriteAST -> LiaRewrite
  | LamulposAST -> Lamulpos
  | LamulnegAST -> Lamulneg
  | BindAST -> Bind
  | FinsAST -> Fins
  | QcnfAST -> Qcnf
  | AllsimpAST -> Allsimp
  | RarerewriteAST -> Allsimp
  | BfunElimAST -> Hole
  | IteIntroAST -> Hole
  | SameAST -> Same
  | ContAST -> Same
  | HoleAST -> Hole
  | WeakenAST -> Weaken
  | FlattenAST -> Flatten
  | AnchorAST -> Hole
  | DischargeAST -> Hole
  | SubproofAST c -> Hole



(* Object Language Utilities *)

(* Get expression modulo aliasing *)
let rec get_expr = function
  | Not t -> Not (get_expr t)
  | And ts -> And (List.map get_expr ts)
  | Or ts -> Or (List.map get_expr ts)
  | Imp ts -> Imp (List.map get_expr ts)
  | Xor ts -> Xor (List.map get_expr ts)
  | Ite ts -> Ite (List.map get_expr ts)
  | Forall (ls, t) -> Forall (ls, (get_expr t))
  | Eq (t1, t2) -> Eq (get_expr t1, get_expr t2)
  | App (s, ts) -> App (s, (List.map get_expr ts))
  | STerm t -> 
      let t' = try get_sterm t with
               | Debug s -> 
                raise (Debug ("| get_expr: can't find sterm "^t^" |"^s)) in
      get_expr t'
  | NTerm (s, t) -> NTerm (s, (get_expr t))
  | Lt (t1, t2) -> Lt (get_expr t1, get_expr t2)
  | Leq (t1, t2) -> Leq (get_expr t1, get_expr t2)
  | Gt (t1, t2) -> Gt (get_expr t1, get_expr t2)
  | Geq (t1, t2) -> Geq (get_expr t1, get_expr t2)
  | UMinus t -> UMinus (get_expr t)
  | Plus (t1, t2) -> Plus (get_expr t1, get_expr t2)
  | Minus (t1, t2) -> Minus (get_expr t1, get_expr t2)
  | Mult (t1, t2) -> Mult (get_expr t1, get_expr t2)
  | e -> e

let get_expr_cl (c : clause) = List.map get_expr c


(* Equality/Negation of terms modulo double negation elimination and symmetry of equality *)

(* Returns number of negations at head of term, and term without negations *)
let rec negs_term (t : term) (i : int) : (int * term) =
  (match t with 
  | Not t' -> negs_term t' (i+1)
  | t' -> (i, t'))

(* Equality modulo double negation elimination and symmetry of equality (but not equivalence). *)
let rec eq_mod_dneg_symm (t1 : term) (t2 : term) : bool =
  let t1 = get_expr t1 in
  let t2 = get_expr t2 in
  let check_arg_lists (x : term list) (y : term list) : bool =
    if List.length x = List.length y then
      List.fold_left (&&) true (List.map2 (eq_mod_dneg_symm) x y)
    else false in
  let t1_negs, t1_bare = negs_term t1 0 in
  let t2_negs, t2_bare = negs_term t2 0 in
  if (t1_negs mod 2) <> (t2_negs mod 2) then false
  else
    match t1_bare, t2_bare with
    | And xs, And ys -> check_arg_lists xs ys
    | Or xs, Or ys -> check_arg_lists xs ys
    | Imp xs, Imp ys -> check_arg_lists xs ys
    | Xor xs, Xor ys -> check_arg_lists xs ys
    | Ite xs, Ite ys -> check_arg_lists xs ys
    | App (f1, xs), App (f2, ys) -> f1 = f2 && check_arg_lists xs ys
    | Eq (x, y), Eq (a, b) ->
      let is_term = (fun x -> match snd (process_term_aux x) with
                              | Form.Atom h ->
                                  (match Atom.type_of h with
                                    | SmtBtype.Tbool -> false
                                    | _ -> true)
                              | _ -> false) in
      if (is_term x && is_term y && is_term a && is_term b) then
        (x = a && y = b) || (x = b && y = a)
      else
        (x = a && y = b)
    | _, _ -> t1_bare = t2_bare

(* Negation modulo double negation elimination and symmetry of equality. *)
let neg_mod_dneg_symm (t1 : term) (t2 : term) : bool =
  let t1 = get_expr t1 in
  let t2 = get_expr t2 in
  let t1_negs, t1_bare = negs_term t1 0 in
  let t2_negs, t2_bare = negs_term t2 0 in
  (eq_mod_dneg_symm t1_bare t2_bare) && ((t1_negs mod 2) <> (t2_negs mod 2))

(* Remove duplicates in terms (meta) equality of terms modulo double negation elimination and
   symmetry of (object) equality *)
let to_uniq_mod_dneg_symm = to_uniq eq_mod_dneg_symm

(* Term equality modulo alpha renaming of foralls *)

let type_eq (t1 : typ) (t2 : typ) : bool =
  match t1, t2 with
  | Int, Int -> true
  | Bool, Bool -> true
  | Unintr s1, Unintr s2 -> s1 = s2
  | _, _ -> false

let rec term_eq_alpha (subs : (string * string) list) (t1 : term) (t2 : term) : bool =
  let t1 = get_expr t1 in
  let t2 = get_expr t2 in
  let check_arg_lists (x : term list) (y : term list) : bool =
    if List.length x = List.length y then
      List.fold_left (&&) true (List.map2 (term_eq_alpha subs) x y)
    else false
  in match t1, t2 with
  | True, True -> true
  | False, False -> true
  | Not t1', Not t2' -> term_eq_alpha subs t1' t2'
  | And ts1, And ts2 -> check_arg_lists ts1 ts2
  | Or ts1, Or ts2 -> check_arg_lists ts1 ts2
  | Imp ts1, Imp ts2 -> check_arg_lists ts1 ts2
  | Xor ts1, Xor ts2 -> check_arg_lists ts1 ts2
  | Ite ts1, Ite ts2 -> check_arg_lists ts1 ts2
  | Forall (xs, t1'), Forall (ys, t2') ->
      raise (Debug ("| term_eq_alpha: checking equality of forall inside forall |"))
  | Eq (t11, t12), Eq (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | App (f1, t1'), App (f2, t2') -> f1 = f2 && check_arg_lists t1' t2'
  | Var x, Var y -> x = y || 
    List.exists (fun (a, b) -> a = x && b = y || a = y && b = x) subs
  | STerm x, STerm y -> x = y
  | NTerm (s1, t1'), NTerm (s2, t2') -> s1 = s2 && term_eq_alpha subs t1' t2'
  | Int i, Int j -> i = j
  | Lt (t11, t12), Lt (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | Leq (t11, t12), Leq (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | Gt (t11, t12), Gt (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | Geq (t11, t12), Geq (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | UMinus t1', UMinus t2' -> term_eq_alpha subs t1' t2'
  | Plus (t11, t12), Plus (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | Minus (t11, t12), Minus (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | Mult (t11, t12), Mult (t21, t22) -> term_eq_alpha subs t11 t21 && term_eq_alpha subs t12 t22
  | _ -> false

let rec term_eq (t1 : term) (t2 : term) : bool =
  let t1 = get_expr t1 in
  let t2 = get_expr t2 in
  let check_arg_lists (x : term list) (y : term list) : bool =
    if List.length x = List.length y then
      List.fold_left (&&) true (List.map2 term_eq x y)
    else false
  in match t1, t2 with
  | True, True -> true
  | False, False -> true
  | Not t1', Not t2' -> term_eq t1' t2'
  | And ts1, And ts2 -> check_arg_lists ts1 ts2
  | Or ts1, Or ts2 -> check_arg_lists ts1 ts2
  | Imp ts1, Imp ts2 -> check_arg_lists ts1 ts2
  | Xor ts1, Xor ts2 -> check_arg_lists ts1 ts2
  | Ite ts1, Ite ts2 -> check_arg_lists ts1 ts2
  | Forall (xs, t1'), Forall (ys, t2') ->
      let subs = List.map2 (fun (x, tx) (y, ty) -> (x, y)) xs ys in
      (List.length xs = List.length ys) &&
      (List.fold_left (&&) true 
        (List.map2 (fun (x, tx) (y, ty) -> type_eq tx ty) xs ys)) && 
      term_eq_alpha subs t1' t2'
  | Eq (t11, t12), Eq (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | App (f1, t1'), App (f2, t2') -> f1 = f2 && check_arg_lists t1' t2'
  | Var x, Var y -> x = y
  (* This allows equality over shared terms and other shared terms or 
     regular terms. Note that we expect perfect sharing - if the same 
     term is given 2 different names in a proof and the names are checked
     for equality, this function would return false *)
  | STerm x, s -> (match s with
                  | STerm y -> x = y
                  | t -> let x' = get_sterm x in
                         term_eq x' t)
  | NTerm (s1, t1'), NTerm (s2, t2') -> s1 = s2 && term_eq t1' t2'
  | Int i, Int j -> i = j
  | Lt (t11, t12), Lt (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | Leq (t11, t12), Leq (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | Gt (t11, t12), Gt (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | Geq (t11, t12), Geq (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | UMinus t1', UMinus t2' -> term_eq t1' t2'
  | Plus (t11, t12), Plus (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | Minus (t11, t12), Minus (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | Mult (t11, t12), Mult (t21, t22) -> term_eq t11 t21 && term_eq t12 t22
  | _ -> false


(* Convert certificates to strings for debugging *)

let rec string_of_certif (c : certif) : string = 
  match c with
  | s :: t -> (string_of_step s)^"\n"^(string_of_certif t)
  | [] -> ""
and string_of_step (s : step) : string = 
  match s with
  | (i, r, c, p, a) -> 
    let r' = string_of_rule r in
    let c' = string_of_clause c in
    let p' = List.fold_left concat_sp "" p in
    let a' = List.fold_left concat_sp "" a in
    "("^i^", "^r'^", "^c'^", ["^p'^"], ["^a'^"])"
and string_of_rule (r : rule) : string =
  match r with
  | AssumeAST -> "AssumeAST"
  | TrueAST -> "TrueAST"
  | FalsAST -> "FalsAST"
  | NotnotAST -> "NotnotAST"
  | ThresoAST -> "ThresoAST"
  | ResoAST -> "ResoAST"
  | TautAST -> "TautAST"
  | ReflAST -> "ReflAST"
  | TransAST -> "TransAST"
  | CongAST -> "CongAST"
  | AndintroAST -> "AndintroAST"
  | EqreAST -> "EqreAST"
  | EqtrAST -> "EqtrAST"
  | EqcoAST -> "EqcoAST"
  | EqcpAST -> "EqcpAST"
  | AndAST -> "AndAST"
  | NorAST -> "NorAST"
  | OrAST -> "OrAST"
  | NandAST -> "NandAST"
  | Xor1AST -> "Xor1AST"
  | Xor2AST -> "Xor2AST"
  | Nxor1AST -> "Nxor1AST"
  | Nxor2AST -> "Nxor2AST"
  | ImpAST -> "ImpAST"
  | Nimp1AST -> "Nimp1AST"
  | Nimp2AST -> "Nimp2AST"
  | Equ1AST -> "Equ1AST"
  | Equ2AST -> "Equ2AST"
  | Nequ1AST -> "Nequ1AST"
  | Nequ2AST -> "Nequ2AST"
  | AndpAST -> "AndpAST"
  | AndnAST -> "AndnAST"
  | OrpAST -> "OrpAST"
  | OrnAST -> "OrnAST"
  | Xorp1AST -> "Xorp1AST"
  | Xorp2AST -> "Xorp2AST"
  | Xorn1AST -> "Xorn1AST"
  | Xorn2AST -> "Xorn2AST"
  | ImppAST -> "ImppAST"
  | Impn1AST -> "Impn1AST"
  | Impn2AST -> "Impn2AST"
  | Equp1AST -> "Equp1AST"
  | Equp2AST -> "Equp2AST"
  | Equn1AST -> "Equn1AST"
  | Equn2AST -> "Equn2AST"
  | Ite1AST -> "Ite1AST"
  | Ite2AST -> "Ite2AST"
  | Itep1AST -> "Itep1AST"
  | Itep2AST -> "Itep2AST"
  | Iten1AST -> "Iten1AST"
  | Iten2AST -> "Iten2AST"
  | Nite1AST -> "Nite1AST"
  | Nite2AST -> "Nite2AST"
  | ConndefAST -> "ConndefAST"
  | AndsimpAST -> "AndsimpAST"
  | OrsimpAST -> "OrsimpAST"
  | NotsimpAST -> "NotsimpAST"
  | ImpsimpAST -> "ImpsimpAST"
  | EqsimpAST -> "EqsimpAST"
  | BoolsimpAST -> "BoolsimpAST"
  | AcisimpAST -> "AcisimpAST"
  | ItesimpAST -> "ItesimpAST"
  | EqualsimpAST -> "EqualsimpAST"
  | DistelimAST -> "DistelimAST"
  | LageAST -> "LageAST"
  | LiageAST -> "LiageAST"
  | LataAST -> "LataAST"
  | LadeAST -> "LadeAST"
  | DivsimpAST -> "DivsimpAST"
  | ProdsimpAST -> "ProdsimpAST"
  | UminussimpAST -> "UminussimpAST"
  | MinussimpAST -> "MinussimpAST"
  | SumsimpAST -> "SumsimpAST"
  | CompsimpAST -> "CompsimpAST"
  | LarweqAST -> "LarweqAST"
  | ArithpolynormAST -> "ArithpolynormAST"
  | LiaRewriteAST -> "LiaRewriteAST"
  | LamulposAST -> "LamulposAST"
  | LamulnegAST -> "LamulnegAST"
  | BindAST -> "BindAST"
  | FinsAST -> "FinsAST"
  | QcnfAST -> "QcnfAST"
  | AllsimpAST -> "AllsimpAST"
  | RarerewriteAST -> "RarerewriteAST"
  | BfunElimAST -> "BfunElimAST"
  | IteIntroAST -> "IteIntroAST"
  | SameAST -> "SameAST"
  | ContAST -> "ContAST"
  | HoleAST -> "HoleAST"
  | WeakenAST -> "WeakenAST"
  | FlattenAST -> "FlattenAST"
  | AnchorAST -> "AnchorAST"
  | DischargeAST -> "DischargeAST"
  | SubproofAST c -> "SubproofAST\n\t"^(string_of_certif c)^"\t"
and string_of_typ (t : typ) : string =
  match t with
  | Int -> "Int"
  | Bool -> "Bool"
  | Unintr s -> "(Unintr "^s^")"
and concat_sp x y = x^" "^y
and string_of_term (t : term) : string = 
  match t with
  | True -> "(true)"
  | False -> "(false)"
  | Not t -> "(not "^(string_of_term t)^")"
  | And ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(and "^args^")"
  | Or ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(or "^args^")"
  | Imp ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(imp "^args^")"
  | Xor ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(xor "^args^")"
  | Ite ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(ite "^args^")"
  | Forall (xs, t) -> let args = List.fold_left concat_sp "" (List.map (fun (s,t) -> "(s : "^(string_of_typ t)^")") xs) in
      "(forall "^args^", "^(string_of_term t)^")"
  | Eq (t1, t2) -> "("^(string_of_term t1)^" = "^(string_of_term t2)^")"
  | Dist ts -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
      "(distinct "^args^")"
  | App (f, ts) -> let args = List.fold_left concat_sp "" (List.map string_of_term ts) in
                                "("^f^" ("^args^"))"
  | Var v -> v
  | STerm s -> (try string_of_term (get_expr t) with
               | Debug f -> s)
  | NTerm (s, t) -> "("^(string_of_term t)^" :named "^s^")"
  (* | Let (xs, t) -> let args = List.fold_left concat_sp "" (List.map (fun (s,t) -> "(s := "^(string_of_term t)^")") xs) in 
  "(let "^args^" in "^(string_of_term t)^")"*)
  | Int i -> string_of_int i
  | Lt (t1, t2) -> "("^(string_of_term t1)^" < "^(string_of_term t2)^")"
  | Leq (t1, t2) -> "("^(string_of_term t1)^" <= "^(string_of_term t2)^")"
  | Gt (t1, t2) -> "("^(string_of_term t1)^" > "^(string_of_term t2)^")"
  | Geq (t1, t2) -> "("^(string_of_term t1)^" >= "^(string_of_term t2)^")"
  | UMinus (Int i) -> string_of_int (-i)
  | UMinus t -> "("^"-"^(string_of_term t)^")"
  | Plus (t1, t2) -> "("^(string_of_term t1)^" + "^(string_of_term t2)^")"
  | Minus (t1, t2) -> "("^(string_of_term t1)^" - "^(string_of_term t2)^")"
  | Mult (t1, t2) -> "("^(string_of_term t1)^" * "^(string_of_term t2)^")"
and string_of_clause (c : clause) =
  let args = List.fold_left concat_sp "" (List.map (fun x -> "("^string_of_term x^")") c) in
  "(cl "^args^")"

let head_term (t : term) : string = 
  match t with
  | True -> "True"
  | False -> "False"
  | Not _ -> "Not _"
  | And _ -> "And _"
  | Or _ -> "Or _"
  | Imp _ -> "Imp _"
  | Xor _ -> "Xor _"
  | Ite _ -> "Ite _"
  | Forall _ -> "Forall _"
  | Eq _ -> "Eq of _"
  | Dist _ -> "Dist _"
  | App _ -> "App _"
  | Var _ -> "Var _"
  | STerm _ -> "STerm _"
  | NTerm _ -> "NTerm _"
  (* | Let _ -> "Let _" *)
  | Int _ -> "Int _"
  | Lt _ -> "Lt _"
  | Leq _ -> "Leq _"
  | Gt _ -> "Gt _"
  | Geq _ -> "Geq _"
  | UMinus _ -> "UMinus _"
  | Plus _ -> "Plus _"
  | Minus _ -> "Minus _"
  | Mult _ -> "Mult _"
  
  
  
(* Preprocessing steps/transformations over certificate *)


(* => Transformation Step: Replace named terms by their aliases, and store the alias-term 
      mapping in a hash table *)
let rec store_shared_terms_t (t : term) : term =
  match t with
  | True | False -> t
  | Not t' -> Not (store_shared_terms_t t')
  | And ts -> And (List.map store_shared_terms_t ts)
  | Or ts -> Or (List.map store_shared_terms_t ts)
  | Imp ts -> Imp (List.map store_shared_terms_t ts)
  | Xor ts -> Xor (List.map store_shared_terms_t ts)
  | Ite ts -> Ite (List.map store_shared_terms_t ts)
  | Forall (xs, t') -> Forall (xs, (store_shared_terms_t t'))
  | Eq (t1, t2) -> Eq ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Dist ts -> Dist (List.map store_shared_terms_t ts)
  | App (f, ts) -> App (f, (List.map store_shared_terms_t ts))
  | Var s -> Var s
  | STerm s -> STerm s
  | NTerm (s, t') -> let t'' = store_shared_terms_t t' in
                     add_sterm s t''; STerm s
  (*| Let (xs, t') -> 
      let xs' = List.map (fun (x, t'') -> (x, store_shared_terms_t t'')) xs in 
    Let (xs', (store_shared_terms_t t'))*)
  | Int i -> Int i
  | Lt (t1, t2) -> Lt ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Leq (t1, t2) -> Leq ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Gt (t1, t2) -> Gt ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Geq (t1, t2) -> Geq ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | UMinus t' -> UMinus (store_shared_terms_t t')
  | Plus (t1, t2) -> Plus ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Minus (t1, t2) -> Minus ((store_shared_terms_t t1), (store_shared_terms_t t2))
  | Mult (t1, t2) -> Mult ((store_shared_terms_t t1), (store_shared_terms_t t2))

let store_shared_terms_cl (c : clause) : clause =
  List.map store_shared_terms_t c

let rec store_shared_terms (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, SubproofAST subcl, cl, p, a) :: t ->
        aux ((i, SubproofAST (store_shared_terms subcl), cl, p, a) :: acc) t
    | (i, r, cl, p, a) :: t ->
        aux ((i, r, (store_shared_terms_cl cl), p, a) :: acc) t
    | [] -> List.rev acc
  in aux [] c


(* => Transformation Step: Process forall_inst rule by:
      1. Ignoring all alpha renaming sub-proofs 
      2. Dealing with the qnt_cnf rule 
      3. Finding the lemma from the inputs and passing it as a premise
         to forall_inst 
         Replacing the clause in the forall_inst rule by its instance *)

(* Returns the id of the assumption in c which is identical to t *)
let rec find_lemma (t : term) (c : certif) : id =
  match c with
  | (i, r, cl, p, a) :: tl ->
      (match r, cl with
      | AssumeAST, (t' :: _) when term_eq t t' -> i
      | _ -> find_lemma t tl)
  | [] -> raise (Debug ("| find_lemma: can't find lemma to be instantiated by forall_inst |"))

(* Remove premise from all resolutions and transitivities in certif *)
let remove_res_trans_premise (i : id) (c : certif) : certif =
  List.map (fun s -> match s with
               | (i', r, c, p, a) when (r = ResoAST || r = ThresoAST || r = TransAST) ->
                    (i', r, c, (remove i p), a)
               | s -> s) c
let process_fins (c : certif) : certif =
  let rec process_fins_aux (acc : certif) (c : certif) (cog : certif) : certif =
    match c with
    (* Step 1 *)
    | (i1, AnchorAST, c1, p1, a1) :: (i2, ReflAST, c2, p2, a2) ::
      (i3, CongAST, c3, p3, a3)   :: (i4, BindAST, c4, p4, a4) ::
      (i5, Equp2AST, c5, p5, a5)  :: (i6, ThresoAST, c6, p6, a6) :: t ->
        process_fins_aux acc (remove_res_trans_premise i6 t) cog
    (* Step 2 *)
    | (_, QcnfAST, c, _, _) :: t ->
        (* Ignoring this rule assuming no transformation is performed,
           we need to handle this rule for more complex CNF
           transformations of quantified formulas*)
        process_fins_aux acc t cog
    (* Step 3 *)
    | (i, FinsAST, c, p, a) :: tl ->
        let st = (match (try (List.hd c) with | Failure _ ->
                        raise (Debug ("| process_fins: clause produced by forall_inst is empty at id "^i^" |"))) with
        | Or [e; t2] ->
          let t = get_expr e in
            (match t with
            | Not t ->
                let lem = try find_lemma t cog with
                  | Debug s -> raise
                    (Debug ("| process_fins: failing at id "^i^" |"^s)) in
                (i, FinsAST, [t2], [lem], [])
            | _ -> raise (Debug
                ("| process_fins: arg of forall_inst expected to be (or (Not lemma) instance) at "
                 ^i^" |")))
        | _ -> raise (Debug
               ("| process_fins: arg of forall_inst expected to be an `or` at "
                ^i^" |")))
        in process_fins_aux (st :: acc) tl cog
    | ircpa :: t -> process_fins_aux (ircpa :: acc) t cog
    | [] -> List.rev acc
  in process_fins_aux [] c c


(* => Transformation Step: Remove notnot rule occurrences from certificate *)
(* ASSUMPTION: We assume that a ~~x is stored as just x by process_term *)
(* A proof that eliminates ~~ by:
     ...
   -------   ---------not_not
   ~~x v C    ~~~x v x
  --------------------reso
         x v C
  can be replaced by the following, since double negations 
  are implicitly simplified at the term level
    ...
   -------
    x v C
  --------reso
    x v C
*)
let rec process_notnot (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, NotnotAST, cl, p, a) :: tl -> aux acc (remove_res_trans_premise i tl)
    | (i, SubproofAST subcl, cl, p, a) :: tl ->
        aux ((i, SubproofAST (process_notnot subcl), cl, p, a) :: acc) tl
    | h :: tl -> aux (h :: acc) tl
    | [] -> List.rev acc
  in aux [] c


(* => Transformation Step: elaborate `and_intro` rule occurrences into an explicit,
   checker-verified derivation.
   and_intro asserts its conclusion directly from its premises, with nothing in between for 
   the checker to verify:
     p1   p2   ...   pn
    --------------------and_intro
         (p1 ^ ... ^ pn)
   can be replaced by:
    ----------------------------------andn
     (p1 ^ ... ^ pn) v ~p1 v ... v ~pn      p1   p2   ...   pn
    -----------------------------------------------------------reso
                        (p1 ^ ... ^ pn)
*)
let rec process_and_intro (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, AndintroAST, cl, p, a) :: tl ->
      (match cl with
       | [conj] ->
         (match get_expr conj with
          | And ps ->
            let andni = generate_id () in
            let andncl = And ps :: List.map (fun x -> Not x) ps in
            aux ((((i, ResoAST, cl, andni :: p, [])) ::
                  (((andni, AndnAST, andncl, [], [])) :: acc))) tl
          | _ -> raise (Debug ("| process_and_intro: expecting the conclusion of and_intro to be an `and` at id "^i^" |")))
       | _ -> raise (Debug ("| process_and_intro: expecting a singleton clause at id "^i^" |")))
    | (i, SubproofAST subcl, cl, p, a) :: tl ->
      aux ((i, SubproofAST (process_and_intro subcl), cl, p, a) :: acc) tl
    | h :: tl -> aux (h :: acc) tl
    | [] -> List.rev acc
  in aux [] c


(* => Transformation Step: Remove Same rules that come from
      symmetry, contraction, reordering, and factoring rules from the certificate
      that restate an earlier clause with the same literals (deduplicated/reordered) *)
(*
   For example, the following certificate:
     (step x ...)
     ...
     (step y ... :rule symm :premises (x))
     ...
     (step z ... :premises (y, ...))
   
   changes to:
     (step x ...)
     ...
     (step z ... :premises (x, ...)) 
   where we store symm as Same
*)
let replace_prem (x : id) (y : id) (c : certif) : certif =
   let rec aux (acc : certif) (c : certif) : certif =
     match c with
     | (i, SubproofAST subcl, cl, p, a) :: tl ->
         aux ((i, SubproofAST (aux [] subcl), cl, (replace x y p), a) :: acc) tl
     | (i, r, cl, p, a) :: tl -> aux ((i, r, cl, (replace x y p), a) :: acc) tl
     | [] -> List.rev acc
   in aux [] c
(* Returns true if Eq (p, q) is a term equality (which we can remove from our certificates 
   because SMTCoq reasons modulo symmetry of term equality) and false otherwise (when
   the equality is actually an iff) *)
let eq_is_symmetrized (p : term) (q : term) : bool =
  match snd (process_term_aux p), snd (process_term_aux q) with
  | Form.Atom h1, Form.Atom _ ->
      (match Atom.type_of h1 with SmtBtype.Tbool -> false | _ -> true)
  | _, _ -> false


(* Builds proof of `p iff q -> q iff p` with a fresh id *)
let build_eq_symm_tautology (p : term) (q : term) : (certif * id) =
  let eqp1i = generate_id () in
  let eqn1i = generate_id () in
  let resi1 = generate_id () in
  let eqp2i = generate_id () in
  let eqn2i = generate_id () in
  let resi2 = generate_id () in
  let taut_id = generate_id () in
  ([(eqp1i, Equp1AST, [Not (Eq (p, q)); p; Not q], [], []);
    (eqn1i, Equn1AST, [Eq (q, p); Not q; Not p], [], []);
    (resi1, ResoAST, [Not (Eq (p, q)); Not q; Eq (q, p)], [eqp1i; eqn1i], []);
    (eqp2i, Equp2AST, [Not (Eq (p, q)); Not p; q], [], []);
    (eqn2i, Equn2AST, [Eq (q, p); q; p], [], []);
    (resi2, ResoAST, [Not (Eq (p, q)); q; Eq (q, p)], [eqp2i; eqn2i], []);
    (taut_id, ResoAST, [Not (Eq (p, q)); Eq (q, p)], [resi1; resi2], [])],
   taut_id)

(* When a symmetry step proves `x = y` from `y = x` and `x` and `y` are terms, we process this step
   by simply removing it. Howqever, if `x` and `y` are formulas, then the proof must
   be replaced by a sound proof generated using `build_eq_symm_tautology`. This is 
   because SMTCoq reasons modulo symmtery for equality of terms but not for iff of formulas. *)
let process_same (c : certif) : certif =
   let rec aux (acc : certif) (c : certif) : certif =
     match c with
     | (i, SameAST, cl, p, _) :: tl ->
         let ogi = (match p with
                    | [p1] -> p1
                    | _ -> raise (Debug ("| process_same : expecting a Same rule to have exactly one premise at id "^i^" |"))) in
         let lit = match cl with
                   | [l] -> Some (get_expr l)
                   | _ -> None in
         (match lit with
          | Some (Eq (q, p')) when eq_is_symmetrized q p' -> aux acc (replace_prem i ogi tl)
          | Some (Not (Eq (q, p'))) when eq_is_symmetrized q p' -> aux acc (replace_prem i ogi tl)
          | Some (Eq (q, p')) ->
              let taut_steps, taut_id = build_eq_symm_tautology p' q in
              let final = (i, ResoAST, [Eq (q, p')], [taut_id; ogi], []) in
              aux (final :: (List.rev_append taut_steps acc)) tl
          | Some (Not (Eq (q, p'))) ->
              let taut_steps, taut_id = build_eq_symm_tautology q p' in
              let final = (i, ResoAST, [Not (Eq (q, p'))], [taut_id; ogi], []) in
              aux (final :: (List.rev_append taut_steps acc)) tl
          | Some _ | None -> aux acc (replace_prem i ogi tl))
     | (i, SubproofAST subcl, cl, p, a) :: tl ->
         aux ((i, SubproofAST (aux [] subcl), cl, p, a) :: acc) tl
     | h :: tl -> aux (h :: acc) tl
     | [] -> List.rev acc
   in aux [] c
(* TODO?: We need to differentiate these because symmetries must be resolved before transitivity, 
   but contraction should be resolved after everything else is done. Currently we just put process_same at the end
let rec process_cont (c : certif) : certif =
   match c with
   | (i, ContAST, _, p, _) :: tl -> let ogi = (match p with
                                    | [p1] -> p1
                                    | _ -> raise (Debug ("| process_cont : expecting a Contraction rule to have exactly one premise at id "^i^" |"))) in
                                    process_cont (replace_prem i ogi tl)
   | (i, SubproofAST subcl, cl, p, a) :: tl -> let subcl' = process_cont subcl in
     (i, SubproofAST subcl', cl, p, a) :: process_cont tl
   | h :: tl -> h :: process_cont tl
   | [] -> []*)


(* => Transformation Step: Remove occurrences of the cong rule using other rules 
      including eq_congruent, eq_congruent_pred, reso *)
(* This can be divided into 4 cases:
      Output         Input       Interpreted?      Encoding
      -------------------------------------------------------------------
      Bool           _           _                 Using eq_congruent_pred
      Bool           Bool        Yes               Using connective rules
      Non-bool       _           _                 Using eq_congr
   Note that even though we don't differentiate terms and formulas at the AST level,
   SMTCoq does differentiate them. This is due to veriT's previous stratification of
   terms and formulas, and complicates things for us because many of these differences
   must be inferred from the alethe certificates.
*)

(* Given a function/predicate application, for each arg, return the arg itself
   and a bool specifying whether the arg is a formula or a (non-boolean) term.
   Used to determine implicit arguments in a congruence rule application,
   and the encoding of implicit eqalities *)
let rec get_args_isfrms (t : term) : (term * bool) list =
   match get_expr t with
   | True | False | Int _ -> raise (Debug ("| get_args_isfrms : attempting congruence over constants |"))
   | Forall _ -> raise (Debug ("| get_args_isfrms : congruence over forall application unsupported |"))
   (* | Let (xs, t) -> TODO: need to look at t after let substitution raise (Debug ("| get_args_isfrms : congruence over lets unsupported |")) *)
   | Var _ -> raise (Debug ("| get_args_isfrms : attempting congruence over variable application |"))
   | Not x ->  [(x, true)]
   | UMinus x -> [(x, false)]
   | Plus (x, y) | Minus (x, y) | Mult (x, y) -> [(x, false); (y, false)]
   | Lt (x, y) | Leq (x, y) | Gt (x, y) | Geq (x, y) ->
      List.map (fun x -> (x, (match snd (process_term_aux x) with
                              | Form.Atom _ -> false
                              | _ -> true))) [x; y]
   | And xs | Or xs | Imp xs | Xor xs -> List.map (fun x -> (x, true)) xs
   | Eq (x, y) -> List.map (fun x -> (x, (match snd (process_term_aux x) with 
                                         | Form.Atom _ -> false 
                                         | _ -> true))) [x; y]
   | Ite xs | App (_, xs) | Dist xs -> List.map (fun x -> (x, (match snd (process_term_aux x) with
                                                | Form.Atom _ -> false
                                                | _ -> true))) xs
   | NTerm (_, t) -> get_args_isfrms t
   | STerm s -> try get_args_isfrms (get_sterm s) with
                | Debug s -> raise (Debug ("| get_args : unable to dereference shared term |"^s))

(* Fetches a premise's own equality literal from its (possibly-modified) clause, the same
   lookup `cong_find_implicit_args` does inline for its own explicit premises. *)
let get_prem_eq (pid : id) (i : id) (cog : certif) : term =
  match get_cl pid cog with
  | Some c -> (try List.find (fun y -> match get_expr y with Eq _ -> true | _ -> false) c with
               | Not_found -> raise (Debug ("| get_prem_eq: premise "^pid^" to cong has no equalities at id "^i^" |")))
  | None -> raise (Debug ("| get_prem_eq: can't fetch premise "^pid^" to congr at id "^i^" |"))

(* SMTCoq's +/-/* are binary whereas the solver (cvc5) may emit n-ary applications.
  fold_nary_arith_prem gives the n-ary application in terms of binary applications.
  Converts:
  -----             ------            ------
  a = a'            b = b'            c = c'
  --------------------------------------------cong
          (+ a b c) = (+ a' b' c')
  to:
    ------  ------    --------------------------------eqcong
    a = a'  b = b'    ~(a = a'), ~(b = b'), a+b = a'+b
    --------------------------------------------------res   --------  -----------------------------------------------eqcong
                      (a+b) = (a'+b')                        c = c'   ~(a+b = a'+b'), ~(c=c'), (a+b)+c) = ((a'+b')+c'
                      -----------------------------------------------------------------------------------------------res
                                                        ((a+b)+c) = ((a'+b')+c')
*)
let rec fold_nary_arith_prem (i : id) (fx : term) (fy : term) (p : id list) (cog : certif) : (step list * id * term) =
  match p with
  | [pid] -> ([], pid, get_prem_eq pid i cog)
  | [] -> raise (Debug ("| fold_nary_arith_prem: expecting at least one premise at id "^i^" |"))
  | _ ->
    (match get_expr fx, get_expr fy with
     | (Plus (fx1, fx2), Plus (fy1, fy2))
     | (Minus (fx1, fx2), Minus (fy1, fy2))
     | (Mult (fx1, fx2), Mult (fy1, fy2)) ->
        let n = List.length p in
        let rec split k l = match k, l with
          | 0, _ -> ([], l)
          | _, [] -> ([], [])
          | k, h :: t -> let (a, b) = split (k-1) t in (h :: a, b) in
        let p_left, p_lastl = split (n-1) p in
        let p_last = (match p_lastl with
                      | [x] -> x
                      | _ -> raise (Debug ("| fold_nary_arith_prem: expecting exactly one remaining premise at id "^i^" |"))) in
        let (steps1, id1, eq1) = fold_nary_arith_prem i fx1 fy1 p_left cog in
        let eq2 = get_prem_eq p_last i cog in
        let eq_full = Eq (fx, fy) in
        let eqci = generate_id () in
        let stepi = generate_id () in
        (* steps1's own dependencies must appear before it, so it comes first: the certificate
           list is in forward dependency order (earliest premise first), matching the convention
           established by build_eq_symm_tautology and consumed the same way (List.rev_append
           onto a reverse accumulator) by every caller of this function. *)
        (steps1 @
         [(eqci, EqcoAST, [Not eq1; Not eq2; eq_full], [], []);
          (stepi, ResoAST, [eq_full], [eqci; id1; p_last], [])],
         stepi, eq_full)
     | _ -> raise (Debug ("| fold_nary_arith_prem: expecting matching Plus/Minus/Mult shapes with more premises than a flat top-level argument count at id "^i^" |")))

(*
  Example:
  1. x = y
  2. a = b
  3. f x T b = f y T a by cong(1,2)
  Given (i) the equality in the result
        (ii) the ids for the equalities in the premise
        (iii) the certificate
  Return (i) flattened list of certificates representing the steps for each implicit argument
         (ii) ordered list of (prem_id, prem_eq) pairs representing the id of the premise and
              the equality it proves (this includes implicit and explicit premises)
*)
(* Whether t's own value is Boolean-typed (a term-level atom of SmtBtype Tbool, or a
   compound formula). Used below, in cong_find_implicit_args, to pick which fact an implicit
   (unchanged) congruence argument needs: Equn1AST/Equn2AST (the iff derivation) when t is
   Boolean, plain ReflAST (term equality) otherwise. *)
let is_bool_valued (t : term) : bool =
  match snd (process_term_aux t) with
  | Form.Atom h -> (match Atom.type_of h with SmtBtype.Tbool -> true | _ -> false)
  | _ -> true

let cong_find_implicit_args ~(allow_none : bool) (i: id) (ft : term) (p : params) (cog : certif) : (step list * ((id option * term) list)) =
   match get_expr ft with
   | Eq (fx, fy) when (List.length p > 2) &&
                      (match get_expr fx, get_expr fy with
                       | (Plus _, Plus _) | (Minus _, Minus _) | (Mult _, Mult _) -> true
                       | _ -> false) ->
       let fx1, fy1 = (match get_expr fx, get_expr fy with
                       | (Plus (fx1,_), Plus (fy1,_))
                       | (Minus (fx1,_), Minus (fy1,_))
                       | (Mult (fx1,_), Mult (fy1,_)) -> fx1, fy1
                       | _ -> assert false) in
       let n = List.length p in
       let rec split k l = match k, l with
         | 0, _ -> ([], l)
         | _, [] -> ([], [])
         | k, h :: t -> let (a, b) = split (k-1) t in (h :: a, b) in
       let p_left, p_lastl = split (n-1) p in
       let p_last = (match p_lastl with
                     | [x] -> x
                     | _ -> raise (Debug ("| cong_find_implicit_args: expecting exactly one remaining premise at id "^i^" |"))) in
       let (steps1, id1, eq1) = fold_nary_arith_prem i fx1 fy1 p_left cog in
       let eq2 = get_prem_eq p_last i cog in
       (steps1, [(Some id1, eq1); (Some p_last, eq2)])
   | Eq (fx, fy) -> let n = List.length (try get_args_isfrms fx with
                                        | Debug s -> raise (Debug ("| cong_find_implicit_args: checking for implicit args, can't get args to app at id "^i^" |"^s))) in
                   (* no implicit equalities *)
                   if (n = List.length p) then
                     let ptuples = List.map (fun x -> (match (get_cl x cog) with
                                           (* ASSUMPTION: ideally this would be a singleton clause with the premise equality,
                                              but it could have been modified, in which case we return the first equality in the clause
                                              that we find. If clauses are modified to add more equalities before the equality that
                                              we care about, then this would fetch the wrong equality *)
                                           | Some z -> (x, get_expr (try (List.find (fun y -> match (get_expr y) with
                                                                       | Eq _ -> true
                                                                       | _ -> false) z) with
                                                           | Not_found -> raise (Debug ("| cong_find_implicit_args: premise "^x^" to cong has no equalities at id "^i^" |"))))
                                           | None -> raise (Debug ("| cong_find_implicit_args: can't fetch premises to congr (no implicit equalities case) at id "^i^" |")))) p in
                     ([], List.map (fun (x, eq) -> (Some x, eq)) ptuples)
                   (* at least 1 implicit equality *)
                   else
                     (* Congruence over equality is a special case. Since we have to check modulo symmetry
                        the arguments may be reversed, which we don't account for in other functions. We 
                        reverse the equality here so that they can be checked pairwise *)
                     let fx', fy' = (match fx, fy with
                                     | Eq (x, y), Eq (a, b) when (x = b || y = a) -> Eq (y, x), Eq (a, b)
                                     | _, _ -> fx, fy) in
                     (* get an (argument, is_form) pair for each arg of fx and fy *)
                     let fxas_isfrms = (try get_args_isfrms fx' with
                                        | Debug s -> raise (Debug ("| cong_find_implicit_args: getting args of first function app, can't get args to app at id "^i^" |"^s))) in
                     let fyas_isfrms = (try get_args_isfrms fy' with
                                        | Debug s -> raise (Debug ("| cong_find_implicit_args: getting args of second function app, can't get args to app at id "^i^" |"^s))) in
                     (* get all equalities from params *)
                     let p_ids_eqs = List.map (fun x -> (match (get_cl x cog) with
                                             | Some c -> let eq = get_expr (try (List.find (fun y -> match (get_expr y) with
                                                                            | Eq _ -> true
                                                                            | _ -> false) c) with
                                                                  | Not_found -> raise (Debug ("| cong_find_implicit_args: premise "^x^" to cong has no equalities at id "^i^" |"))) in
                                                         (x, eq)
                                             | None -> raise (Debug ("| cong_find_implicit_args: can't fetch premises to congr (implicit equalities case) at id "^i^" |")))) p in
                     (* function that checks pairwise equality of arguments *)
                     (* For a Boolean-typed (fx_isfrm) unchanged position, when `allow_none` (only
                        for the top-level "congruence over functions" caller, never for "congruence
                        over predicates" - see its own comment there), no synthesized premise is
                        built here at all - unlike the non-Boolean case (which synthesizes a genuine
                        term-level ReflAST fact, a sound Abop(BO_eq,x,x) atom that get_eq et al.
                        already handle fine), `Eq(fxa',fxa')` for a Boolean term always compiles (via
                        process_term_aux's own Eq case) to an Fiff form, never an Abop(BO_eq,_,_)
                        atom - so no derivation of it would be usable as a congruence premise by
                        veritSyntax.ml's get_eq-based machinery. Instead this position is tagged
                        `None`, consumed by veritSyntax.ml's process_congr, which (as a fallback only
                        reached when no explicit/synthesized premise matches - never changing
                        behavior for the existing, working non-Boolean case) accepts a `None` entry
                        for a position whose two arguments are already the same atom - exactly what
                        the checker's own check_congr/build_congr already supports natively. *)
                     let rec f (fxas_isfrms : (term * bool) list) (fyas_isfrms : (term * bool) list) (p_ids_eqs : (id * term) list) : (step list * ((id option * term) list)) =
                        match fxas_isfrms, fyas_isfrms, p_ids_eqs with
                        | (fxa, fx_isfrm) :: fxat, (fya, fy_isfrm) :: fyat, (pid, Eq (px, py)) :: p_ids_eqs_t ->
                           let fxa' = get_expr fxa in
                           let fya' = get_expr fya in
                           let px' = get_expr px in
                           let py' = get_expr py in
                           (* no implicit equality *)
                           if ((fxa' = px' && fya' = py') || (fxa' = py' && fya' = px')) then
                              let (imp, ptuples) = f fxat fyat p_ids_eqs_t in
                              (imp, (Some pid, (Eq (px', py'))) :: ptuples)
                           (* implicit equality found *)
                           else if (fxa' = fya') then
                              let (imp, ptuples) = f fxat fyat ((pid, Eq (px', py')) :: p_ids_eqs_t) in
                              if is_bool_valued fxa' && allow_none then
                                (imp, (None, Eq (fxa', fya')) :: ptuples)
                              else
                                let impi = generate_id () in
                                let cert = (if is_bool_valued fxa' then
                                             let eqn1i = generate_id () in
                                             let eqn2i = generate_id () in
                                             (eqn1i, Equn1AST, [Eq (fxa', fya'); fxa'], [], []) ::
                                             (eqn2i, Equn2AST, [Eq (fxa', fya'); Not fxa'], [], []) ::
                                             (impi, ResoAST, [Eq (fxa', fya')], [eqn1i; eqn2i], []) :: imp
                                           else
                                             (impi, ReflAST, [Eq (fxa', fya')], [], []) :: imp) in
                                (cert, (Some impi, Eq (fxa', fya')) :: ptuples)
                           else
                              raise (Debug ("| cong_find_implicit_args.f: can't find implicit premise to congr at id "^i^" |"))
                        (* implicit equalities at the end *)
                        | (fxa, fx_isfrm) :: fxat, (fya, fy_isfrm) :: fyat, [] ->
                           let fxa' = get_expr fxa in
                           let fya' = get_expr fya in
                           if (fxa' = fya') then
                              let (imp, ptuples) = f fxat fyat [] in
                              if is_bool_valued fxa' && allow_none then
                                (imp, (None, Eq (fxa', fya')) :: ptuples)
                              else
                                let impi = generate_id () in
                                let cert = (if is_bool_valued fxa' then
                                             let eqn1i = generate_id () in
                                             let eqn2i = generate_id () in
                                             (eqn1i, Equn1AST, [Eq (fxa', fya'); fxa'], [], []) ::
                                             (eqn2i, Equn2AST, [Eq (fxa', fya'); Not fxa'], [], []) ::
                                             (impi, ResoAST, [Eq (fxa', fya')], [eqn1i; eqn2i], []) :: imp
                                           else
                                             (impi, ReflAST, [Eq (fxa', fya')], [], []) :: imp) in
                                (cert, (Some impi, Eq (fxa', fya')) :: ptuples)
                           else
                              raise (Debug ("| cong_find_implicit_args.f: can't find implicit premise to congr at id "^i^" |"))
                        | [], [] ,[] -> ([], [])
                        | _ -> raise (Debug ("| cong_find_implicit_args.f: number of arguments don't match with premises at id "^i^" |"))
                     in f fxas_isfrms fyas_isfrms p_ids_eqs
   | _ -> raise (Debug ("| cong_find_implicit_args: expecting head of clause to be an equality at id "^i^" |"))

(* For each element of `l`, whether it's the first occurrence of that value in the list.
   Used by `process_cong`'s `Or`-congruence case to detect a duplicate disjunct *)
let first_occurrence_mask (l : term list) : bool list =
  let seen = ref [] in
  List.map (fun t ->
    let te = get_expr t in
    if List.mem te !seen then false
    else (seen := te :: !seen; true)) l

(* Takes a list of (premise id, equality) pairs, e.g. from cong_find_implicit_args.
   Returns the premise ids, keeping only the first one for each distinct equality value.
   Prevents unsound resolutions when steps are elaborated *)
let dedup_prem_ids (ptuples : (id * term) list) : id list =
  List.rev (fst (List.fold_left
    (fun (acc, seen) (pid, peq) ->
      if List.exists (eq_mod_dneg_symm peq) seen then (acc, seen)
      else (pid :: acc, peq :: seen))
    ([], []) ptuples))

(* Given a cong step that derives
      a_1 = b_1   ...   a_n = b_n
    ---------------------------------
    a_1 ^ ... ^ a_n = b_1 ^ ... ^ b_n
  `and_cong_prem_fact` takes
    `i`, the id of the derivation,
    `tgt` one side's arg list, ex: [a_1; ... ; a_n]
    `peq` is a premise equality between `a_i` (`x`) and `b_i` (`y`)
    `pid` is `peq`'s id
  and returns a fresh id and the steps deriving
    `~(And tgt) v other` where `other` is whichever of `x`/`y` is *not* in 
    `tgt` - i.e. "if `tgt`'s conjunction is true, so is `other`". This lets 
    a premise be folded into an `andp`-unfold-based derivation the same
    way a directly-matching premise would. *)
let and_cong_prem_fact (i : id) (tgt : term list) (pid : id) (peq : term) (x : term) (y : term) : id * step list =
  let tgt_conn = And tgt in
  match (try Some (findi (term_eq y) tgt) with Debug _ -> None) with
  | Some ind ->
    let eqp1i = generate_id () in
    let resi1 = generate_id () in
    let andpi = generate_id () in
    let resi2 = generate_id () in
    (resi2,
     [(eqp1i, Equp1AST, [Not peq; x; Not y], [], []);
      (resi1, ResoAST, [x; Not y], [eqp1i; pid], []);
      (andpi, AndpAST, [Not tgt_conn; y], [], [string_of_int ind]);
      (resi2, ResoAST, [Not tgt_conn; x], [resi1; andpi], [])])
  | None ->
    let ind = try findi (term_eq x) tgt with
              | Debug s -> raise (Debug ("| process_cong: neither side of premise "^pid^" to `and` congruence is a member of the target argument list at id "^i^" |"^s)) in
    let eqp2i = generate_id () in
    let resi1 = generate_id () in
    let andpi = generate_id () in
    let resi2 = generate_id () in
    (resi2,
     [(eqp2i, Equp2AST, [Not peq; Not x; y], [], []);
      (resi1, ResoAST, [Not x; y], [eqp2i; pid], []);
      (andpi, AndpAST, [Not tgt_conn; x], [], [string_of_int ind]);
      (resi2, ResoAST, [Not tgt_conn; y], [resi1; andpi], [])])

let process_cong (c : certif) : certif =
  let rec process_cong_aux (acc : certif) (c : certif) (cog : certif) : certif =
   match c with
    | (i, CongAST, cl, p, a) :: t ->
        (* To differentiate between the predicate and function case, we need to process
           the clause because we treat equality and iff as the same at the AST level *)
        let c' = try process_cl cl with
                 | Form.NotWellTyped frm -> raise (Debug ("| process_cong: formula "^
                    (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
                 | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
        (match c' with
          | l :: _ ->
            (match cl with
              (* 1. Congruence over equality:
                    x = a   y = b
                  -----------------cong
                  (x = y) = (a = b)
              *)
              | chd :: _ when (match get_expr chd with
                                | Eq (Eq _, Eq _) -> true
                                | _ -> false) ->
                  let eq = get_expr chd in
                  let (x, y, a, b) = (match eq with
                                      | Eq (Eq (x, y), Eq (a, b)) -> (x, y, a, b)
                                      | _ -> assert false) in
                   (* Are x, y, a, b (non-bool) terms or (bool) formulas? *)
                   let is_frm = try (
                      match Form.pform l with
                      | Fapp (Fiff, args) -> (match Form.pform (Array.get args 0), Form.pform (Array.get args 1) with
                                              | Fapp (Fiff, args0), Fapp (Fiff, args1) -> 
                                                  is_form (Array.get args0 0) && is_form (Array.get args0 1)
                                              | _, _ -> false)
                      | _ -> false
                    ) with
                    | Form.NotWellTyped frm -> raise (Debug ("| process_cong: formula "^
                         (Form.pform_to_string frm)^" is not well-typed at id "^i^" |")) in
                   (* Find any implicit premises *)
                   (* imp will store the steps for the implicit premise, if any;
                      pids is a list of ids of all the premises including implicit ones;
                      prem_negs is a list of the negatations of all premises *)
                    let imp, pids, prem_negs =
                    (match p with
                    | [p'] -> 
                       let p1, p2 =
                          match get_cl p' cog with
                          | Some (lit :: _) ->
                             (match get_expr lit with
                              | Eq (x, a) -> (x, a)
                              | _ -> raise (Debug ("| process_cong: expecting premise of cong to be an equality at id "^i^" |")))
                          | _ -> raise (Debug ("| process_cong: expecting premise of cong to be an equality at id "^i^" |")) in
                       let impi = generate_id () in
                       (* find implicit premise modulo symmetry *)
                       let q1, q2, ps = 
                          if      (p1 = x && p2 = a) || (p1 = a && p2 = x) then (y, b, [p'; impi])
                          else if (p1 = x && p2 = b) || (p1 = b && p2 = x) then (y, a, [p'; impi])
                          else if (p1 = y && p2 = a) || (p1 = a && p2 = y) then (x, b, [impi; p'])
                          else if (p1 = y && p2 = b) || (p1 = b && p2 = y) then (x, a, [impi; p'])
                          else raise (Debug ("| process_cong: can't find implicit premise for cong over eq at id "^i^" |")) in
                       let cert = if is_frm then
                                    let eqn1i = generate_id () in
                                    let eqn2i = generate_id () in
                                    [(eqn1i, Equn1AST, [Eq (q1, q2); q1], [], []);
                                     (eqn2i, Equn2AST, [Eq (q1, q2); Not q2], [], []);
                                     (impi, ResoAST, [Eq (q1, q2)], [eqn1i; eqn2i], [])]
                                  else
                                    [(impi, ReflAST, [Eq (q1, q2)], [], [])] in
                       (cert, 
                        ps, 
                        [Not (Eq (q1, q2)); Not (Eq (p1, p2))])
                    | [_; _] ->
                       let prem_negs' = 
                        List.map (fun x -> (match get_cl x cog with
                           (* ASSUMPTION: ideally this would be a singleton clause with the premise equality,
                              but it could have been modified, in which case we return the first equality in the clause
                              that we find. If clauses are modified to add more equalities before the equality that
                              we care about, then this would fetch the wrong equality *)
                          | Some z -> (try Not (List.find (fun y -> match (get_expr y) with
                                                   | Eq _ -> true
                                                   | _ -> false) z) with
                                      | Not_found -> raise (Debug ("| process_cong: premise "^x^" to cong has no equalities at id "^i^" |")))
                          | None -> raise (Debug ("| process_cong: can't fetch premises to congr (no implicit equalities case) at id "^i^" |")))) p in
                       ([], 
                        p,
                        prem_negs')
                    | _ -> raise (Debug ("| process_cong: cong has 0 or > 2 premises at id "^i^" |"))) in
                    (* x, y, a, b are (non-bool) terms *)
                    if (not is_frm) then
                      (*
                        Convert a proof of the form:
                        -----       -----
                        x = a       y = b
                        -----------------cong
                        (x = y) = (a = b)
                        to:
                              (1)                      (2)                 (3)                     (4)
                        ----------------------------------------res  -----------------------------------------res  -----    -----
                        x != a, y != b, a = b, (x = y) = (a = b)     x != a, y != b, a != b, (x = y) = (a = b)     x = a    y = b
                        ---------------------------------------------------------------------------------------------------------res
                                                                     (x = y) = (a = b)
                        where:
                        -----------------------------eqtrans
                        x != a, y != b, x != y, a = b       --(1)
                        -------------------------------eqn2
                        (x = y) = (a = b), x = y, a = b     --(2)
                        -----------------------------eqtrans
                        x != a, y != b, a != b, x = y       --(3)
                        ---------------------------------eqn1
                        (x = y) = (a = b), x != y, a != b   --(4) 
                      *)
                        let eqcpi1 = generate_id () in
                        let eqcpi2 = generate_id () in
                        let eqn2i = generate_id () in
                        let eqn1i = generate_id () in
                        let resi1 = generate_id () in
                        let resi2 = generate_id () in
                        let xy = Eq (x, y) in
                        let ab = Eq (a, b) in
                        (* Here, we also account for variants 
                            x = a       y = a             x = a       x = b
                            -----------------     and     -----------------
                            (x = y) = (a = a)             (x = x) = (a = b)
                        *)
                        let der1, der2 = 
                          if a = b then
                            [(resi1, EqtrAST, (prem_negs @ [xy]), [], [])], 
                            [(eqn1i, Equn1AST, [eq; Not xy; Not ab], [], []);
                             (eqcpi2, EqreAST, [ab], [], []);
                             (resi2, ResoAST, ([eq; Not xy]), [eqcpi2; eqn1i], [])]
                          else if x = y then
                            [(eqn1i, Equn1AST, [eq; Not xy; Not ab], [], []);
                             (eqcpi1, EqtrAST, (prem_negs @ [ab]), [], []);
                             (resi1, ResoAST, (prem_negs @ [eq; Not xy]), [eqn1i; eqcpi1], [])],
                            [(resi2, EqreAST, ([xy]), [], [])]
                          else
                            [(eqcpi1, EqtrAST, (prem_negs @ [Not xy; ab]), [], []);
                             (eqn2i, Equn2AST, [eq; xy; ab], [], []);
                             (resi1, ResoAST, (prem_negs @ [ab; eq]), [eqcpi1; eqn2i], [])],
                            [(eqcpi2, EqtrAST, (prem_negs @ [Not ab; xy]), [], []);
                             (eqn1i, Equn1AST, [eq; Not xy; Not ab], [], []);
                             (resi2, ResoAST, (prem_negs @ [Not ab; eq]), [eqcpi2; eqn1i], [])] in
                          (process_cong_aux ((((i, ResoAST, [eq], resi1 :: resi2 :: pids, [])) :: ((List.rev_append der2 ((List.rev_append der1 ((List.rev_append imp (acc))))))))) t cog)
                    (* x, y, a, b are (bool) formulas *)
                    else
                    (* iff predicate *)
                      (* How many unique elements exist in x, y, a, b? *)
                      let _, numdist = List.fold_left (fun (l, n) x -> if List.mem x l then (l, n)
                                                                       else (x :: l, n + 1)) ([], 0) [x; y; a; b] in
                      (* Case: 3 of x, y, a, b are syntactically equal *)
                      if numdist = 2 then
                        let eqn1i = generate_id () in
                        process_cong_aux ((((i, ResoAST, [eq], eqn1i :: pids, [])) :: ((((eqn1i, Equn1AST, eq :: prem_negs, [], [])) :: ((List.rev_append imp (acc))))))) t cog
                      else
                      (* ASSUMPTION: we are not doing anything special for numdist = 3, so it falls back to the numdist = 4 case *)
                      (* Case: x, y, a, b are distinct
                        -----  ---------------eqp1                                                                             
                        y = b  ~(y = b), y, ~b                                                                                 
                        ----------------------res  ----------------eqp1  -----------eqn2  -------------------------------eqn2  
                                y, ~b              ~(x = y),  x, ~y      a = b, a, b      (x = y) = (a = b), x = y, a = b      
                                -----------------------------------------------------------------------------------------res   
                                                                (x = y) = (a = b), a = b, x, a --(1)                           

                                                        -----  ---------------eqp2
                                                        y = b  ~(y = b), ~y, b
                                                        ----------------------res  -----------eqn2  --------------eqp1  -------------------------------------eqn1  -----  ---------------eqp1
                                                                ~y, b              x = y, x, y      ~(a = b), a ~b      (x = y) = (a = b), ~(x = y), ~(a = b)      x = a  ~(x = a), x, ~a
                        ------------------------------(1)       ---------------------------------------------------------------------------------------------res   ----------------------res 
                        (x = y) = (a = b), a = b, x, a                                           (x = y) = (a = b), ~(a = b), x, a                                          x, ~a
                        ---------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                         (x = y) = (a = b), x --(2)

                        -----  ---------------eqp2
                        x = a  ~(x = a), ~x, a
                        ----------------------res  --------------------(2)
                                ~x, a              (x = y) = (a = b), x
                                ---------------------------------------                                                                                                             
                                         (x = y) = (a = b), a --(3)

                                                                                                         -----  ---------------eqp2
                                                                                                         y = b  ~(y = b), ~y, b
                        -------------------------------------eqn1  -------------eqn1  -------------eqn1  ----------------------res  --------------------(3)  --------------------(2)  -----  ---------------eqp1
                        (x = y) = (a = b), ~(x = y), ~(a = b)      a = b, ~a, ~b      x = y, ~x, ~y              ~y, b              (x = y) = (a = b), a     (x = y) = (a = b), x     y = b  ~(y = b), y, ~b
                        ---------------------------------------------------------------------------------------------------------------------------------------------------------res  ----------------------res 
                                                                                              (x = y) = (a = b), ~y --(4)                                                                       y, ~b
                                                                                              -----------------------------------------------------------------------------------------------------res
                                                                                                                                        (x = y) = (a = b), ~b --(5)

                                                             ---------------eqp2  ---------------------(4)  --------------------(2)  ---------------eqp2  ---------------------(5)  --------------------(3)
                                                             ~(x = y), ~x, y      (x = y) = (a = b), ~y     (x = y) = (a = b), x     ~(a = b), ~a, b      (x = y) = (a = b), ~b     (x = y) = (a = b), a
                        -------------------------------eqn2  -------------------------------------------------------------------res  -------------------------------------------------------------------res
                        (x = y) = (a = b), x = y, a = b                       (x = y) = (a = b), ~(x = y)                                               (x = y) = (a = b), ~(a = b)
                        -----------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                               (x = y) = (a = b)
                     *)
                       (* Get premise ids *)
                       let p1 = List.nth pids 0 in
                       let p2 = List.nth pids 1 in
                       (* Given (x = y) = (a = b) in the conclusion, *)
                       (* 1. Generate ~(y = b), y, ~b by eqp1 and resolve it with y = b to get y, ~b *)
                       let ynotb, ynotbi = 
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i1 = generate_id () in
                          let resi1 = generate_id () in
                          ([(eqp1i1, Equp1AST, [Not (Eq (y, b)); y; Not b], [], []);
                            (resi1, ResoAST, [y; Not b], [p2; eqp1i1], [])], 
                           [resi1]) in
                       (* 2. Generate ~(x = y),  x, ~y by eqp1, a = b, a, b by eqn2, (x = y) = (a = b), x = y, a = b by eqn2 and resolve all of them with 1. to get (x = y) = (a = b), a = b, x, a *)
                       let eqp1i2 = generate_id () in
                       let eqn2i1 = generate_id () in
                       let eqn2i2 = generate_id () in
                       let resi2 = generate_id () in
                       (* 3. Generate ~(y = b), ~y, b by eqp2, and resolve it with y = b to get ~y, b *)
                       let notyb, notybi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i1 = generate_id () in
                          let resi3 = generate_id () in
                          ([(eqp2i1, Equp2AST, [Not (Eq (y, b)); Not y; b], [], []);
                            (resi3, ResoAST, [Not y; b], [p2; eqp2i1], [])], 
                           [resi3]) in
                       (* 4. Generate x = y, x, y by eqn2, ~(a = b), a ~b by eqp1, (x = y) = (a = b), ~(x = y), ~(a = b) by eqn1, and resolve all of them with 3. to get (x = y) = (a = b), ~(a = b), x, a *)
                       let eqn2i3 = generate_id () in
                       let eqp1i3 = generate_id () in
                       let eqn1i1 = generate_id () in
                       let resi4 = generate_id () in
                       (* 5. Generate ~(x = a), x, ~a by eqp1 and resolve it with x = a to get x, ~a *)
                       let xnota, xnotai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i4 = generate_id () in
                          let resi5 = generate_id () in
                          ([(eqp1i4, Equp1AST, [Not (Eq (x, a)); x; Not a], [], []);
                            (resi5, ResoAST, [x; Not a], [p1; eqp1i4], [])],
                           [resi5]) in
                       (* 6. Resolve 2., 4., and 5. to get (x = y) = (a = b), x *)
                       let resi6 = generate_id () in
                       (* 7. Generate ~(x = a), ~x, a by eqp2 and resolve with x = a to get ~x, a *)
                       let notxa, notxai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i2 = generate_id () in
                          let resi7 = generate_id () in
                          ([(eqp2i2, Equp2AST, [Not (Eq (x, a)); Not x; a], [], []);
                            (resi7, ResoAST, [Not x; a], [p1; eqp2i2], [])],
                           [resi7]) in
                       (* 8. Resolve 6. and 7. to get (x = y) = (a = b), a *)
                       let eqa, eqai1, eqai2 = 
                        if x = a then [], [], resi6 (* this derivation is unnecessary and unsound for refl equality, except in one place where it is replaced by derivation resi6 *)
                        else
                          let resi8 = generate_id () in
                          (notxa @                       
                           [(resi8, ResoAST, [eq; a], resi6 :: notxai, [])],
                           [resi8],
                           resi8) in
                       (* 9. Resolve (x = y) = (a = b), ~(x = y), ~(a = b) by eqn1 (reuse from 4.), a = b, ~a, ~b by eqn1, x = y, ~x, ~y by eqn1, 3., 8., and 6. to get (x = y) = (a = b), ~y *)
                       let eqn1i2 = generate_id () in
                       let eqn1i3 = generate_id () in
                       let resi9 = generate_id () in
                       (* 10. Resolve 9. and 1. to get (x = y) = (a = b), ~b *)
                       let resi10 = generate_id () in
                       (* 11. Resolve ~(x = y), ~x, y by eqp2, 9., and 6. to get  (x = y) = (a = b), ~(x = y) *)
                       let eqp2i3 = generate_id () in
                       let resi11 = generate_id () in
                       (* 12. Resolve ~(a = b), ~a, b by eqp2, 10., and 8. to get (x = y) = (a = b), ~(a = b) *)
                       let eqp2i4 = generate_id () in
                       let resi12 = generate_id () in
                       process_cong_aux ((((i, ResoAST, [eq], [eqn2i2; resi11; resi12], [])) :: ((((resi12, ResoAST, [eq; Not (Eq (a, b))], [eqp2i4; resi10; eqai2], [])) :: ((((eqp2i4, Equp2AST, [Not (Eq (a, b)); Not a; b], [], [])) :: ((((resi11, ResoAST, [eq; Not (Eq (x, y))], [eqp2i3; resi9; resi6], [])) :: ((((eqp2i3, Equp2AST, [Not (Eq (x, y)); Not x; y], [], [])) :: ((((resi10, ResoAST, [eq; Not b], resi9 :: ynotbi, [])) :: ((((resi9, ResoAST, [eq; Not y], [eqn1i1; eqn1i2; eqn1i3] @ notybi @ eqai1 @ [resi6], [])) :: ((List.rev_append eqa ((((eqn1i3, Equn1AST, [Eq (x, y); Not x; Not y], [], [])) :: ((((eqn1i2, Equn1AST, [Eq (a, b); Not a; Not b], [], [])) :: ((((resi6, ResoAST, [eq; x], [resi2; resi4] @ xnotai, [])) :: ((List.rev_append xnota ((((resi4, ResoAST, [eq; Not (Eq (a, b)); x; a], notybi @ [eqn2i3; eqp1i3; eqn1i1], [])) :: ((((eqn1i1, Equn1AST, [eq; Not (Eq (x, y)); Not (Eq (a, b))], [], [])) :: ((((eqp1i3, Equp1AST, [Not (Eq (a, b)); a; Not b], [], [])) :: ((((eqn2i3, Equn2AST, [Eq (x, y); x; y], [], [])) :: ((List.rev_append notyb ((((resi2, ResoAST, [eq; Eq (a, b); x; a], ynotbi @ [eqp1i2; eqn2i1; eqn2i2], [])) :: ((((eqn2i2, Equn2AST, [eq; Eq (x, y); Eq (a, b)], [], [])) :: ((((eqn2i1, Equn2AST, [Eq (a, b); a; b],[], [])) :: ((((eqp1i2, Equp1AST, [Not (Eq (x, y)); x; Not y], [], [])) :: ((List.rev_append ynotb ((List.rev_append imp (acc))))))))))))))))))))))))))))))))))))))))))))))) t cog
              | _ ->
                let conc = get_expr (try (List.hd cl) with | Failure _ -> 
                                     raise (Debug ("| process_cong: clause produced by cong is empty at id "^i^" |"))) in
                (* 2. Congruence over functions *)
                if is_eq l then
                  (*
                     Convert a proof of the form:
                     ...
                     x = a              y = b
                     ------------------------cong
                         f(x, y) = f(a, b)

                     to:
                     ...
                     -------------------------------------eqcong
                     ~(x = a), ~(y = b), (f(x,y) = f(a,b))          x = a    y = b
                     --------------------------------------------------------------res
                                           f(x,y) = f(a,b)   
                  *)
                  let imp, ptuples = try (cong_find_implicit_args ~allow_none:true i conc p cog) with
                                     | Debug s -> raise (Debug ("| process_cong: in eq case, can't find premise(s) to congr at id "^i^" |"^s)) in
                  (* Positions tagged `None` need no premise at all: the checker's own
                     process_congr/build_congr already accepts an unmatched position directly
                     when its two arguments are the same atom, so such a position is simply
                     dropped from the EqcoAST fact's own premises/clause entirely. *)
                  let ptuples_some = List.filter_map (fun (pido, eq) -> match pido with
                                      | Some pid -> Some (pid, eq) | None -> None) ptuples in
                  let pids, peqs = List.split ptuples_some in
                  let prem_negs = List.map (fun x -> Not x) peqs in
                  let eqci = generate_id () in
                  (* Deduplicate premises to remove unsound resolutions *)
                  let pids_uniq = dedup_prem_ids ptuples_some in
                    process_cong_aux ((((i, ResoAST, cl, eqci :: pids_uniq, a)) :: ((((eqci, EqcoAST, (prem_negs @ cl), [], [])) :: ((List.rev_append imp (acc))))))) t cog
                (* 3. Congruence over predicates *)
                (* ASSUMPTION: we're assuming that x = a is the first premise and y = b 
                          the second premise to congruence *)
                else if is_iff l then
                  let imp, ptuples = try (cong_find_implicit_args ~allow_none:false i conc p cog) with
                                     | Debug s -> raise (Debug ("| process_cong: in iff case, can't find premise(s) to congr at id "^i^" |"^s)) in
                  (* allow_none:false above means this is always fully Some-tagged (kept as
                     (id option * term) only so both callers of cong_find_implicit_args share the
                     one return type) - unwrapping (shadowing `ptuples` itself, so every use of
                     it below, throughout this And/Or/Imp/Xor/predicate match, needs no further
                     change) is therefore a no-op, not a behavior change. *)
                  let ptuples = List.filter_map (fun (pido, eq) -> match pido with
                                | Some pid -> Some (pid, eq) | None -> None) ptuples in
                  let pids, peqs = List.split ptuples in
                  let prem_negs = List.map (fun x -> Not x) peqs in
                  (* Deduplicate premises to remove unsound resolutions *)
                  let pids = dedup_prem_ids ptuples in
                  let eq = (try (List.hd cl) with | Failure _ ->
                            raise (Debug ("| process_cong: clause produced by cong is empty at id "^i^" |"))) in
                     (match (get_expr eq) with
                     (* and predicate
                        Convert a proof of the form:
                         -----  -----
                         x = a  y = b
                        --------------cong
                         x ^ y = a ^ b 

                        to one of the form:
                        (1)       (2)
                        -------------res
                        x ^ y = a ^ b
                        where (1) and (2) are derived as:
                                             -----   ---------------eqp1                   -----   -----------------eqp1
                                             x = a   ~(x = a), x, ~a                       y = b   ~(y = b), y, ~b
                                             ----------------------res   ------------andp  -------------------------res  ------------andp
                                                    ~a, x                ~(a ^ b), a                ~b, y                ~(a ^ b), b
                        ---------------andn         --------------------------------res             --------------------------------res
                        (x ^ y), ~x, ~y                    ~(a ^ b), x                                           ~(a ^ b), y
                        ----------------------------------------------------------------------------------------------------res  ---------------------------------eqn2
                                                                  ~(a ^ b), (x ^ y)                                              x ^ y = a ^ b, (x ^ y), (a ^ b)     
                                                                  ----------------------------------------------------------------------------------------------res
                                                                                                  x ^ y = a ^ b, (x ^ y) --(1)

                                             -----   ---------------eqp2                  -----   -----------------eqp2
                                             x = a   ~(x = a), ~x, a                      y = b    ~(y = b), ~y, b
                                             -----------------------res  -----------andp  ------------------------res  -----------andp
                                                      ~x, a              ~(x ^ y), x               ~y, b               ~(x ^ y), y
                        ---------------andn           ------------------------------res            -------------------------------res
                        (a ^ b), ~a, ~b                         ~(x ^ y), a                                  ~(x ^ y), b
                        ------------------------------------------------------------------------------------------------res  ---------------------------------eqn1
                                                                    ~(x ^ y), (a ^ b)                                        x ^ y = a ^ b, ~(x ^ y), ~(a ^ b)
                                                                    ------------------------------------------------------------------------------------------res
                                                                                                  x ^ y = a ^ b, ~(x ^ y) --(2)
                         Under both trees, if a premise is a reflexivity, then the derivation from it using eqp1/2, andp and res must be shortened just to an andp
                     *)
                     | Eq (And xs, And ys) ->
                        (* For x1 ^ ... ^ xn = y1 ^ ... ^ ym in the conclusion, *)
                        (* 1. generate x1 ^ ... ^ xn, ~x1, ..., ~xn by andn *)
                        let andni1 = generate_id () in
                        let andns1 = List.map (fun x -> Not x) xs in
                        (* 2. for each non-refl equality x = y in premise, (for refl equalities, simply generate step (iv) by andp)
                              (i) generate ~(x = y), x, ~y by eqp1
                              (ii) resolve it with x = y, to get ~y, x
                              (iii) generate ~(y1 ^ ... ^ ym), y by andp
                              (iv) resolve (ii) and (iii) to get ~(y1 ^ ... ^ ym), x
                           Each position's own fact consumes its own xk = List.nth xs idx
                           positively out of andni1's shared unfold accumulator (`[And xs; Not
                           x1; ...; Not xn]`) - so a genuine duplicate value in xs needs the same
                           first-occurrence-only treatment as per_pos1/per_pos2 use for `or`
                           (see their own comment for why): the accumulator is a set, only the
                           first position sharing a value has anything left to consume. *)
                        let xs_first = first_occurrence_mask xs in
                        let resi1s, res1s = List.fold_left
                          (fun (ris, rs) (idx, (pid, peq)) ->
                            if not (List.nth xs_first idx) then (ris, rs) else
                            let x, y = (match (get_expr peq) with
                                        | Eq (x', y') -> (x', y')
                                        | _ -> raise (Debug ("| process_cong: expecting premise of cong to be equality at id "^i^" instead I have "^(head_term (get_expr peq))^" |"))) in
                            if x = y then
                              let andpi = generate_id () in
                              let ind = string_of_int (findi (term_eq x) ys) in
                              (andpi :: ris,
                               (andpi, AndpAST, [Not (And ys); x], [], [ind]) :: rs)
                            else
                              let resi2, steps = and_cong_prem_fact i ys pid peq x y in
                              (resi2 :: ris, steps @ rs))
                          ([], []) (List.mapi (fun idx pt -> (idx, pt)) ptuples) in
                        (* 3. resolve all clauses form 1. and 2. to get ~(y1 ^ ... ^ ym), x1 ^ ... ^ xn *)
                        let resi1 = generate_id () in
                        (* 4. generate x1 ^ ... ^ xn = y1 ^ ... ^ ym, x1 ^ ... ^ xn, y1 ^ ... ^ ym by eqn2 *)
                        let eqn2i = generate_id () in
                        (* 5. resolve 3. and 4. to get x1 ^ ... ^ xn = y1 ^ ... ^ ym, x1 ^ ... ^ xn *)
                        let resi2 = generate_id () in
                        (* 6. generate y1 ^ ... ^ ym, ~y1, ..., ~ym by andn *)
                        let andni2 = generate_id () in
                        let andns2 = List.map (fun x -> Not x) ys in
                        (* 7. for each non-refl equality x = y in premise, (for refl equalities, simply generate step (iv) by andp)
                              (i) generate ~(x = y), ~x, y by eqp2
                              (ii) resolve it with x = y, to get y, ~x
                              (iii) generate ~(x1 ^ ... ^ xn), x by andp
                              (iv) resolve (ii) and (iii) to get ~(x1 ^ ... ^ xn), y
                           Symmetric to resi1s above: each position consumes its own
                           yk = List.nth ys idx out of andni2's shared unfold accumulator, so a
                           duplicate value in ys needs the same first-occurrence-only treatment,
                           keyed on ys instead of xs. *)
                        let ys_first = first_occurrence_mask ys in
                        let resi2s, res2s = List.fold_left
                          (fun (ris, rs) (idx, (pid, peq)) ->
                            if not (List.nth ys_first idx) then (ris, rs) else
                            let x, y = (match (get_expr peq) with
                                        | Eq (x', y') -> (x', y')
                                        | _ -> raise (Debug ("| process_cong: expecting premise of cong to be equality at id "^i^" |"))) in
                            if x = y then
                               let andpi = generate_id () in
                               let ind = string_of_int (findi (term_eq y) xs) in
                               (andpi :: ris,
                                (andpi, AndpAST, [Not (And xs); y], [], [ind]) :: rs)
                            else
                              let resi2, steps = and_cong_prem_fact i xs pid peq x y in
                              (resi2 :: ris, steps @ rs))
                          ([], []) (List.mapi (fun idx pt -> (idx, pt)) ptuples) in
                        (* 8. resolve all clauses form 6. and 7. to get ~(x1 ^ ... ^ xn), y1 ^ ... ^ ym *)
                        let resi3 = generate_id () in
                        (* 9. generate x1 ^ ... ^ xn = y1 ^ ... ^ ym, ~(x1 ^ ... ^ xn), ~(y1 ^ ... ^ ym) by eqn1 *)
                        let eqn1i = generate_id () in
                        (* 10. resolve 8. and 9. to get x1 ^ ... ^ xn = y1 ^ ... ^ ym, ~(x1 ^ ... ^ xn) *)
                        let resi4 = generate_id () in
                        process_cong_aux ((((i, ResoAST, [eq], [resi2; resi4], [])) :: ((((resi4, ResoAST, [eq; Not (And xs)], [resi3; eqn1i], [])) :: ((((eqn1i, Equn1AST, [eq; Not (And xs); Not (And ys)], [], [])) :: ((((resi3, ResoAST, [Not (And xs); And ys], (andni2 :: resi2s), [])) :: ((List.rev_append ((resi1, ResoAST, [Not (And ys); And xs], (andni1 :: resi1s), []) ::
                         (eqn2i, Equn2AST, [eq; And xs; And ys], [], []) ::
                         (resi2, ResoAST, [eq; And xs], [resi1; eqn2i], []) ::
                         (andni2, AndnAST, (And ys :: andns2), [], []) :: res2s) ((List.rev_append ((andni1, AndnAST, (And xs :: andns1), [], []) :: res1s) ((List.rev_append imp (acc))))))))))))))) t cog
                     (* or predicate
                        Convert a proof of the form:
                         -----  -----
                         x = a  y = b
                        --------------cong
                         x v y = a v b

                        to one of the form:
                        (1)       (2)
                        -------------res
                        x v y = a v b
                        where (1) and (2) are derived as:
                                            -----   ---------------eqp2  -----   -----------------eqp2                                                                          
                                            x = a   ~(x = a), ~x, a      y = b    ~(y = b), ~y, b                                                                               
                        ---------------orp  ----------------------res   -------------------------res  ------------orn    ------------orn                                        
                        ~(x v y), x, y             ~x, a                         ~y, b                (a v b), ~a         (a v b), ~b                                           
                        --------------------------------------------------------------------------------------------------------------res  ---------------------------------eqn2
                                                                    ~(x v y), (a v b)                                                       x v y = a v b, (x v y), (a v b)     
                                              -----------------------------------------------------------------------------------------------------------------------------res  
                                                                                        x v y = a v b, (a v b) --(1)

                                              -----  ---------------eqp1  -----  -----------------eqp1 
                                              x = a  ~(x = a), ~a, x      y = b  ~(y = b), ~b, y       
                        ---------------orp  -----------------------res   ------------------------res  -----------orn  -----------orn
                        ~(a v b), a, b               ~a, x                       ~b, y                (x v y), ~x     (x v y), ~y
                        ---------------------------------------------------------------------------------------------------------res  ---------------------------------eqn1
                                                                          ~(a v b), (x v y)                                            x v y = a v b, ~(x v y), ~(a v b)
                                                                          ---------------------------------------------------------------------------------------------res
                                                                                                              x v y = a v b, ~(a v b) --(2)
                     *)
                     | Eq (Or xs, Or ys) ->
                        (* For `x1 v ... v xn = y1 v ... v ym` in the conclusion, *)
                        (* 1. generate `~(x1 v ... v xn), x1, ..., xn` by `orp` *)
                        let orpi1 = generate_id () in
                        (* 2./3. for position k, (if x_k <> y_k), then
                           generate `~(x_k = y_k), y_k, ~x_k` by `eqp2` resolved with the premise to get
                           `y_k, ~x_k`, then `(y1 v ... v ym), ~y_k` by `orn`.
                           Otherwise, just generate `(y1 v ... v ym), ~y_k` by `orn`.
                           We must also account for the fact that the premise
                           might be `y_k = x_k` instead of `x_k = y_k`.  *)
                        let xs_first = first_occurrence_mask xs in
                        let per_pos1 = List.mapi
                          (fun idx (pid, peq) ->
                            if not (List.nth xs_first idx) then ((None, None), [])
                            else
                            let x, y = (match (get_expr peq) with
                                        | Eq (x', y') -> (x', y')
                                        | _ -> raise (Debug ("| process_cong: expecting premise of cong to be equality at id "^i^" |"))) in
                            let yk = List.nth ys idx in
                            let eqp2i_opt, eqp2_defs =
                              if x = y then (None, [])
                              else if get_expr y = get_expr yk then
                               let i' = generate_id () in
                               let eqp2i = generate_id () in
                               (Some i',
                                [(eqp2i, Equp2AST, [Not peq; Not x; y], [], []);
                                 (i', ResoAST, [Not x; y], [eqp2i; pid], [])])
                              else
                               let i' = generate_id () in
                               let eqp1i = generate_id () in
                               (Some i',
                                [(eqp1i, Equp1AST, [Not peq; x; Not y], [], []);
                                 (i', ResoAST, [x; Not y], [eqp1i; pid], [])])
                            in
                            let orni = generate_id () in
                            let orn_def = (orni, OrnAST, [Or ys; Not yk], [], [string_of_int idx]) in
                            ((eqp2i_opt, Some orni), eqp2_defs @ [orn_def]))
                          ptuples in
                        let ids1 = List.concat_map (fun ((eqp2i_opt, orni_opt), _) ->
                          (match eqp2i_opt with None -> [] | Some id -> [id]) @
                          (match orni_opt with None -> [] | Some id -> [id])) per_pos1 in
                        let defs1 = List.concat_map snd per_pos1 in
                        (* 4. resolve all clauses form 1., 2., and 3., to get `~(x1 v ... v xn), y1 v ... v ym` *)
                        let resi1 = generate_id () in
                        (* 5. generate `x1 v ... v xn = y1 v ... v ym, x1 v ... v xn, y1 v ... v ym` by `eqn2` *)
                        let eqn2i = generate_id () in
                        (* 6. resolve 4. and 5. to get `x1 v ... v xn = y1 v ... v ym, y1 v ... v ym` *)
                        let resi2 = generate_id () in
                        (* 7. generate `~(y1 v ... v ym), y1, ..., ym` by `orp` *)
                        let orpi2 = generate_id () in
                        (* 8./9. for position k, (if x_k <> y_k), then
                          generate `~(x_k = y_k), x_k, ~y_k` by `eqp1` resolved with the premise to get
                          `x_k, ~y_k`, then `(x1 v ... v xn), ~x_k` by `orn`.
                          Otherwise, just generate `(x1 v ... v xn), ~x_k` by `orn`.
                          We must also account for the fact that the premise
                           might be `y_k = x_k` instead of `x_k = y_k`. *)
                        let ys_first = first_occurrence_mask ys in
                        let per_pos2 = List.mapi
                          (fun idx (pid, peq) ->
                            if not (List.nth ys_first idx) then ((None, None), [])
                            else
                            let x, y = (match (get_expr peq) with
                                        | Eq (x', y') -> (x', y')
                                        | _ -> raise (Debug ("| process_cong: expecting premise of cong to be equality at id "^i^" |"))) in
                            let xk = List.nth xs idx in
                            let eqp1i_opt, eqp1_defs =
                              if x = y then (None, [])
                              else if get_expr x = get_expr xk then
                               let i' = generate_id () in
                               let eqp1i = generate_id () in
                               (Some i',
                                [(eqp1i, Equp1AST, [Not peq; x; Not y], [], []);
                                 (i', ResoAST, [x; Not y], [eqp1i; pid], [])])
                              else
                               let i' = generate_id () in
                               let eqp2i = generate_id () in
                               (Some i',
                                [(eqp2i, Equp2AST, [Not peq; Not x; y], [], []);
                                 (i', ResoAST, [Not x; y], [eqp2i; pid], [])])
                            in
                            let orni = generate_id () in
                            let orn_def = (orni, OrnAST, [Or xs; Not xk], [], [string_of_int idx]) in
                            ((eqp1i_opt, Some orni), eqp1_defs @ [orn_def]))
                          ptuples in
                        let ids2 = List.concat_map (fun ((eqp1i_opt, orni_opt), _) ->
                          (match eqp1i_opt with None -> [] | Some id -> [id]) @
                          (match orni_opt with None -> [] | Some id -> [id])) per_pos2 in
                        let defs2 = List.concat_map snd per_pos2 in
                        (* 10. resolve all clauses form 7., 8., and 9., to get `~(y1 v ... v ym), x1 v ... v xn` *)
                        let resi3 = generate_id () in
                        (* 11. generate `x1 v ... v xn = y1 v ... v ym, ~(x1 v ... v xn), ~(y1 v ... v ym)` by `eqn1` *)
                        let eqn1i = generate_id () in
                        (* 12. resolve 10. and 11. to get `x1 v ... v xn = y1 v ... v ym, ~(y1 v ... v ym)` *)
                        let resi4 = generate_id () in
                        process_cong_aux ((((i, ResoAST, [eq], [resi2; resi4], [])) :: ((((resi4, ResoAST, [eq; Not (Or ys)], [resi3; eqn1i], [])) :: ((((eqn1i, Equn1AST, [eq; Not (Or xs); Not (Or ys)], [], [])) :: ((((resi3, ResoAST, [Not (Or ys); Or xs], (orpi2 :: ids2), [])) :: ((List.rev_append ((resi1, ResoAST, [Not (Or xs); Or ys], (orpi1 :: ids1), []) ::
                         (eqn2i, Equn2AST, [eq; Or xs; Or ys], [], []) ::
                         (resi2, ResoAST, [eq; Or xs], [resi1; eqn2i], []) ::
                         (orpi2, OrpAST, (Not (Or ys) :: ys), [], []) ::
                         defs2) ((List.rev_append ((orpi1, OrpAST, (Not (Or xs) :: xs), [], []) ::
                         defs1) ((List.rev_append imp (acc))))))))))))))) t cog
                     (* imp predicate
                        Convert a proof of the form:
                        -----  -----
                        x = a  y = b
                        --------------cong
                        x -> y = a -> b

                        to one of the form:
                              -------------------------------eqn2       -------------------------------------eqn1
                        (1)   x -> y = a -> b, x -> y, a -> b      (2)  x -> y = a -> b, ~(x -> y), ~(a -> b)
                        -------------------------------------res   ------------------------------------------res
                               x -> y = a -> b, x -> y                     x -> y = a -> b, ~(x -> y)
                               ----------------------------------------------------------------------res
                                                         x -> y = a -> b
                        where (1) and (2) are derived as:
                                              -----   ---------------eqp2  -----  -----------------eqp1
                                              x = a   ~(x = a), ~x, a      y = b  ~(y = b), y, ~b      
                        ----------------impp  ------------------------res  ------------------------res 
                        ~(a -> b), ~a, b               ~x, a                        y, ~b              
                        -----------------------------------------------------------------res  ---------impn1  ----------impn2
                                                ~(a -> b), ~x, y                              x -> y, x       x -> y, ~y
                                                ------------------------------------------------------------------------res  
                                                                        ~(a -> b), x -> y  ---(1)                            

                                              -----   -----------------eqp2  -----  ---------------eqp1
                                              y = b    ~(y = b), ~y, b       x = a  ~(x = a), x, ~a    
                        ----------------impp  -------------------------res   -----------------------res
                        ~(x -> y), ~x, y                ~y, b                         x, ~a
                        -------------------------------------------------------------------res  ---------impn1  ----------impn2
                                                ~(x -> y), b, ~a                                a -> b, a       a -> b, ~b
                                                --------------------------------------------------------------------------res  
                                                                        ~(x -> y), a -> b  ---(2)
                     *)
                     | Eq (Imp [x; y], Imp [a; b]) ->
                       let xy = Imp [x; y] in
                       let ab = Imp [a; b] in
                       let eqxa = Eq (x, a) in
                       let eqyb = Eq (y, b) in
                       (* Get premise ids *)
                       let p1 = (match (List.nth ptuples 0) with
                                 | (pid, _) -> pid) in
                       let p2 = (match (List.nth ptuples 1) with
                                 | (pid, _) -> pid) in
                       (* Given `x -> y = a -> b` in the conclusion, *)
                       (* 1. generate `~(x -> y), ~x, y` by `impp` *)
                       let imppi1 = generate_id () in
                       (* 2. generate `~(y = b), ~y, b` by `eqp2` and resolve it with premise `y = b` to get `~y, b` *)
                       let notyb, notybi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i1 = generate_id () in
                          let resi1 = generate_id () in
                          ([(eqp2i1, Equp2AST, [Not eqyb; Not y; b], [], []);
                            (resi1, ResoAST, [Not y; b], [eqp2i1; p2], [])],
                           [resi1]) in
                       (* 3. generate `~(x = a), ~a, x` by `eqp1` and resolve it with premise `x = a` to get `x, ~a` *)
                       let xnota, xnotai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i1 = generate_id () in
                          let resi2 = generate_id () in
                          ([(eqp1i1, Equp1AST, [Not eqxa; x; Not a], [], []);
                            (resi2, ResoAST, [x; Not a], [eqp1i1; p1], [])],
                           [resi2]) in
                       (* 4. resolve clauses from 1., 2., and 3. to get `~(x -> y), b, ~a` *)
                       let resi3 = generate_id () in
                       (* 5. generate `a -> b, a` by `impn1`, and `a -> b, ~b` by `impn2` *)
                       let impn1i1 = generate_id () in
                       let impn2i1 = generate_id () in
                       (* 6. resolve clauses from 4. and 5. to get `~(x -> y), a -> b` *)
                       let resi4 = generate_id () in
                       (* 7. generate `x -> y = a -> b, ~(x -> y), ~(a -> b)` by `eqn1` *)
                       let eqn1i = generate_id () in
                       (* 8. resolve 6. and 7. to get `x -> y = a -> b, ~(x -> y)` *)
                       let resi5 = generate_id () in
                       (* 9. generate `~(a -> b), ~a, b` by `impp` *)
                       let imppi2 = generate_id () in
                       (* 10. generate `~(x = a), ~x, a` by `eqp2` and resolve it with premise `x = a` to get `~x, a` *)
                       let notxa, notxai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i2 = generate_id () in
                          let resi6 = generate_id () in
                          ([(eqp1i2, Equp2AST, [Not eqxa; Not x; a], [], []);
                            (resi6, ResoAST, [Not x; a], [eqp1i2; p1], [])],
                           [resi6]) in
                       (* 11. generate `~(y = b), ~b, y` by `eqp1` and resolve it with premise `y = b` to get `y, ~b` *)
                       let ynotb, ynotbi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i2 = generate_id () in
                          let resi7 = generate_id () in
                          ([(eqp1i2, Equp1AST, [Not eqyb; y; Not b], [], []);
                            (resi7, ResoAST, [y; Not b], [eqp1i2; p2], [])],
                           [resi7]) in
                       (* 12. resolve clauses from 9., 10., and 11. to get `~(a -> b), ~x, y` *)
                       let resi8 = generate_id () in
                       (* 13. generate `x -> y, x` by `impn1`, and `x -> y, ~y` by `impn2` *)
                       let impn1i2 = generate_id () in
                       let impn2i2 = generate_id () in
                       (* 14. resolve clauses from 12. and 13. to get `~(a -> b), x -> y` *)
                       let resi9 = generate_id () in
                       (* 15. generate `x -> y = a -> b, x -> y, a -> b` by `eqn2` *)
                       let eqn2i = generate_id () in
                       (* 16. resolve 14. and 15. to get `x -> y = a -> b, x -> y` *)
                       let resi10 = generate_id () in
                       process_cong_aux ((((i, ResoAST, [eq], [resi10; resi5], [])) :: ((((resi10, ResoAST, [eq; xy], [resi9; eqn2i], [])) :: ((((eqn2i, Equn2AST, [eq; xy; ab], [], [])) :: ((((resi9, ResoAST, [Not ab; xy], [resi8; impn1i2; impn2i2], [])) :: ((((impn2i2, Impn2AST, [xy; Not y], [], [])) :: ((((impn1i2, Impn1AST, [xy; x], [], [])) :: ((((resi8, ResoAST, [Not ab; Not x; y], [imppi2] @ notxai @ ynotbi, [])) :: ((List.rev_append ynotb ((List.rev_append notxa ((((imppi2, ImppAST, [Not ab; Not a; b], [], [])) :: ((((resi5, ResoAST, [eq; Not xy], [resi4; eqn1i], [])) :: ((((eqn1i, Equn1AST, [eq; Not xy; Not ab], [], [])) :: ((((resi4, ResoAST, [Not xy; ab], [resi3; impn1i1; impn2i1], [])) :: ((((impn2i1, Impn2AST, [ab; Not b], [], [])) :: ((((impn1i1, Impn1AST, [ab; a], [], [])) :: ((((resi3, ResoAST, [Not xy; b; Not a], [imppi1] @ notybi @ xnotai, [])) :: ((List.rev_append xnota ((List.rev_append notyb ((((imppi1, ImppAST, [Not xy; Not x; y], [], [])) :: ((List.rev_append imp (acc))))))))))))))))))))))))))))))))))))))))) t cog
                     (* xor predicate
                        Convert a proof of the form:
                         -----  -----
                         x = a  y = b
                        --------------cong
                         x + y = a + b

                        to the following derivation:
                        -----  --------------eqp2
                        y = b  ~(y = b), ~y, b
                        ----------------------res  --------------xorp1  ------------xorn1  ---------------------------eqn2
                                ~y, b              ~(x + y), x, y       a + b, a, ~b       x + y = a + b, x + y, a + b
                                --------------------------------------------------------------------------------------res
                                                                     a + b, x, a --(1)
                        -----  --------------eqp1                                                                                                 -----  --------------eqp1
                        y = b  ~(y = b), y, ~b                                                                                                    x = a  ~(x = a), x, ~a
                        ----------------------res  ------------xorn1  --------------xorp1  ---------------------------------eqn1  -----------(1)  ----------------------res 
                                y, ~b              x + y, x, ~y       ~(a + b), a, b       x + y = a + b, ~(x + y), ~(a + b)      a + b, x, a             x, ~a
                                -------------------------------------------------------------------------------------------------------------------------------res
                                                                                              x --(2)
                        -----  ---------------eqp2
                        x = a  ~(x = a), ~x, a
                        ----------------------res  --(2)
                                ~x, a              x
                                --------------------res
                                          a --(3)
                                                                                                     -----  --------------eqp1
                                                                                                     y = b  ~(y = b), y, ~b
                        ---------------------------------eqn1  ------------xorn2  ------------xorn2  ----------------------res  --(3)  --(2)
                        x + y = a + b, ~(x + y), ~(a + b)      a + b, ~a, b       x + y, ~x, y               y, ~b              a      x
                        ----------------------------------------------------------------------------------------------------------------res
                                                                              y --(4)
                        -----  --------------eqp2
                        y = b  ~(y = b), ~y, b
                        ----------------------res  --(4)
                                ~y, b              y
                                --------------------res
                                          b --(5)
                        ----------------xorp2  --(4)  --(2)
                        ~(x + y), ~x, ~y       y      x
                        -------------------------------res
                                   ~(x + y) --(6)
                        ----------------xorp2  --(5)  --(3)
                        ~(a + b), ~a, ~b       b      a
                        -------------------------------res
                                   ~(a + b) --(7)
                        ---------------------------eqn2  --------(6)  --------(7)
                        x + y = a + b, x + y, a + b      ~(x + y)     ~(a + b)
                        ------------------------------------------------------res
                                           x + y = a + b
                     *)
                     | Eq (Xor [x; y], Xor [a; b]) as eq ->
                       let xorxy = Xor [x; y] in
                       let xorab = Xor [a; b] in
                       let eqxa = Eq (x, a) in
                       let eqyb = Eq (y, b) in
                       (* Get premise ids *)
                       let p1 = (match (List.nth ptuples 0) with
                                 | (pid, _) -> pid) in
                       let p2 = (match (List.nth ptuples 1) with
                                 | (pid, _) -> pid) in
                       (* Given x + y = a + b in the conclusion, *)
                       (* 1. Generate ~(y = b), ~y, b by eqp2 and resolve it with y = b to get ~y, b. *)
                       let notyb, notybi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i1 = generate_id () in
                          let resi1 = generate_id () in
                          ([(eqp2i1, Equp2AST, [Not eqyb; Not y; b], [], []);
                            (resi1, ResoAST, [Not y; b], [eqp2i1; p2], [])],
                           [resi1]) in
                       (* 2. Resolve 1., ~(x + y), x, y by xorp1, a + b, a, ~b by xorn1, and x + y = a + b, x + y, a + b by eqn2 to get a + b, x, a *)
                       let xorp1i1 = generate_id () in
                       let xorn1i1 = generate_id () in
                       let eqn2i1 = generate_id () in
                       let resi2 = generate_id () in
                       (* 3. Generate ~(y = b), y, ~b by eqp1 and resolve it with y = b to get y, ~b.  *)
                       let ynotb, ynotbi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i1 = generate_id () in
                          let resi3 = generate_id () in
                          ([(eqp1i1, Equp1AST, [Not eqyb; y; Not b], [], []);
                            (resi3, ResoAST, [y; Not b], [eqp1i1; p2], [])],
                           [resi3]) in
                       (* 4. Generate ~(x = a), x, ~a by eqp1 and resolve it with x = a to get x, ~a. *)
                       let xnota, xnotai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i2 = generate_id () in
                          let resi4 = generate_id () in
                          ([(eqp1i2, Equp1AST, [Not eqxa; x; Not a], [], []);
                            (resi4, ResoAST, [x; Not a], [eqp1i2; p1], [])],
                           [resi4]) in
                       (* 5. Resolve 3., x + y, x, ~y by xorn1, ~(a + b), a, b by xorp1, x + y = a + b, ~(x + y), ~(a + b) eqn1, 2., and 4. to get x. *)
                       let xorn1i2 = generate_id () in
                       let xorp1i2 = generate_id () in
                       let eqn1i1 = generate_id () in
                       let resi5 = generate_id () in
                       (* 6. Generate ~(x = a), ~x, a by eqp2 and resolve it with x = a to get ~x, a *)
                       let notxa, notxai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i2 = generate_id () in
                          let resi6 = generate_id () in
                          ([(eqp2i2, Equp2AST, [Not eqxa; Not x; a], [], []);
                            (resi6, ResoAST, [Not x; a], [eqp2i2; p1], [])],
                           [resi6]) in
                       (* 7. Resolve 6. and 5. to get a. *)
                       let dera, ai1, ai2 =
                        if x = a then [], [], resi5 (* this derivation is unnecessary and is replaced by a derivation of x (resi5)  *)
                        else
                          let resi7 = generate_id () in
                          ([(resi7, ResoAST, [a], notxai @ [resi5], [])],
                           [resi7],
                           resi7) in
                       (* 8. Resolve x + y = a + b, ~(x + y), ~(a + b) by eqn1 (reuse from 5.), a + b, ~a, b by xorn2, x + y, ~x, y by xorn2, 3., 7., and 5. to get y. *)
                       let xorn2i1 = generate_id () in
                       let xorn2i2 = generate_id () in
                       let resi8 = generate_id () in
                       (* 9. Resolve 1. and 8. to get b. *)
                       let derb, bi =
                        if y = b then [], resi8 (* this derivation is unnecessary and is replaced by a derivation of y (resi8)  *)
                        else
                          let resi9 = generate_id () in
                          ([(resi9, ResoAST, [b], notybi @ [resi8], [])],
                           resi9) in
                       (* 10. Resolve ~(x + y), ~x, ~y by xorp2, 8., and 5. to get ~(x + y). *)
                       let xorp2i1 = generate_id () in
                       let resi10 = generate_id () in
                       (* 11. Resolve ~(a + b), ~a, ~b by xorp2, 9., and 7. to get ~(a + b). *)
                       let xorp2i2 = generate_id () in
                       let resi11 = generate_id () in
                       process_cong_aux ((((i, ResoAST, [eq], [eqn2i1; resi10; resi11], [])) :: ((((resi11, ResoAST, [Not xorab], [xorp2i2; bi; ai2], [])) :: ((((xorp2i2, Xorp2AST, [Not xorab; Not a; Not b], [], [])) :: ((((resi10, ResoAST, [Not xorxy], [xorp2i1; resi8; resi5], [])) :: ((((xorp2i1, Xorp2AST, [Not xorxy; Not x; Not y], [], [])) :: ((List.rev_append derb ((((resi8, ResoAST, [y], [eqn1i1; xorn2i1; xorn2i2] @ ynotbi @ ai1 @ [resi5], [])) :: ((((xorn2i2, Xorn2AST, [xorxy; Not x; y], [], [])) :: ((((xorn2i1, Xorn2AST, [xorab; Not a; b], [], [])) :: ((List.rev_append dera ((List.rev_append notxa ((((resi5, ResoAST, [x], ynotbi @ [xorn1i2; xorp1i2; eqn1i1; resi2] @ xnotai, [])) :: ((((eqn1i1, Equn1AST, [eq; Not xorxy; Not xorab], [], [])) :: ((((xorp1i2, Xorp1AST, [Not xorab; a; b], [], [])) :: ((((xorn1i2, Xorn1AST, [xorxy; x; Not y], [], [])) :: ((List.rev_append xnota ((List.rev_append ynotb ((((resi2, ResoAST, [xorab; x; a], notybi @ [xorp1i1; xorn1i1; eqn2i1], [])) :: ((((eqn2i1, Equn2AST, [eq; xorxy; xorab], [], [])) :: ((((xorn1i1, Xorn1AST, [xorab; a; Not b], [], [])) :: ((((xorp1i1, Xorp1AST, [Not xorxy; x; y], [], [])) :: ((List.rev_append notyb ((List.rev_append imp (acc))))))))))))))))))))))))))))))))))))))))))))))) t cog
                     (* ite predicate
                        -----  ---------------eqp2
                        z = c  ~(z = c), ~z, c
                        ----------------------res  ------------------itep1  ----------------iten1  -------------------------------------------eqn2
                                 ~z, c             ~(ite x y z), x, z       ite a b c, a, ~c       ite x y z = ite a b c, ite x y z, ite a b c
                                --------------------------------------------------------------------------------------------------------------res
                                                                   ite x y z = ite a b c, ite a b c, x, a --(1)
                        -----  ---------------eqp1                                                                                                                                                   -----  ---------------eqp1
                        z = c  ~(z = c), z, ~c                                                                                                                                                       x = a  ~(x = a), x, ~a
                        ----------------------res  ----------------iten1  ------------------itep1  -------------------------------------------------eqn1  --------------------------------------(1)  ----------------------res
                                 z, ~c             ite x y z, x, ~z       ~(ite a b c), a, c       ite x y z = ite a b c, ~(ite x y z), ~(ite a b c)      ite x y z = ite a b c, ite a b c, x, a              x, ~a
                                 ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------res  
                                                                                                           ite x y z = ite a b c, x --(2)
                        -----  ---------------eqp2
                        x = a  ~(x = a), ~x, a
                        ----------------------res  ------------------------(2)
                                 ~x, a             ite x y z = ite a b c, x
                                 ------------------------------------------res
                                        ite x y z = ite a b c, a --(3)
                        y = b  ~(y = b), y, ~b
                        ----------------------res  -------------------itep2  -----------------iten2  -------------------------------------------eqn2  ------------------------(3)  ------------------------(2)
                                 y, ~b             ~(ite a b c), ~a, b       ite x y z, ~x, ~y       ite x y z = ite a b c, ite x y z, ite a b c      ite x y z = ite a b c, a     ite x y z = ite a b c, x
                                 --------------------------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                                     ite x y z = ite a b c, ite x y z --(4)
                     
                        -------------------------------------------------eqn1  --------------------------------(4)
                        ite x y z = ite a b c, ~(ite x y z), ~(ite a b c)      ite x y z = ite a b c, ite x y z
                        ---------------------------------------------------------------------------------------res
                                                ite x y z = ite a b c, ~(ite a b c) --(5)
                        -------------------itep2  --------------------------------(4)  ------------------------(2)
                        ~(ite x y z), ~x, y       ite x y z = ite a b c, ite x y z     ite x y z = ite a b c, x
                        ---------------------------------------------------------------------------------------res
                                                      ite x y z = ite a b c, y --(6)
                        -----------------iten2  -----------------------------------(5)  -----------------------(3)
                        ite a b c, ~a, ~b       ite x y z = ite a b c, ~(ite a b c)     ite x y z = ite a b c, a
                        ----------------------------------------------------------------------------------------res
                                                      ite x y z = ite a b c, ~b --(7)
                        -----  ---------------eqp2
                        y = b  ~(y = b), ~y, b
                        ----------------------res  ------------------------(6)  -------------------------(7)
                                 ~y, b             ite x y z = ite a b c, y     ite x y z = ite a b c, ~b
                                 ------------------------------------------------------------------------res
                                                           ite x y z = ite a b c  
                     *)
                     | Eq (Ite [x; y; z], Ite [a; b; c]) as eq ->
                       (* Get premise ids *)
                       let p1 = (match (List.nth ptuples 0) with
                                 | (pid, _) -> pid) in
                       let p2 = (match (List.nth ptuples 1) with
                                 | (pid, _) -> pid) in
                       let p3 = (match (List.nth ptuples 2) with
                                 | (pid, _) -> pid) in
                       let itexyz = Ite [x; y; z] in
                       let iteabc = Ite [a; b; c] in
                       (* Given ite x y z = ite a b c in the conclusion,
                          1. Generate ~(z = c), ~z, c by eqp2 and resolve it with z = c to get ~z, c *)
                       let notzc, notzci = 
                        if z = c then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i1 = generate_id () in
                          let resi1 = generate_id () in
                          ([(eqp2i1, Equp2AST, [Not (Eq (z, c)); Not z; c], [], []);
                            (resi1, ResoAST, [Not z; c], [eqp2i1; p3], [])],
                           [resi1]) in
                       (* 2. Resolve 1., ~(ite x y z), x, z by itep1, ite a b c, a, ~c by iten1, and ite x y z = ite a b c, ite x y z, ite a b c by 
                             eqn2 to get ite x y z = ite a b c, ite a b c, x, a *)
                       let itep1i1 = generate_id () in
                       let iten1i1 = generate_id () in
                       let eqn2i1 = generate_id () in
                       let resi2 = generate_id () in
                       (* 3. Generate ~(z = c), z, ~c by eqp1 and resolve it with z = c to get z, ~c *)
                       let znotc, znotci =
                        if z = c then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i1 = generate_id () in
                          let resi3 = generate_id () in
                          ([(eqp1i1, Equp1AST, [Not (Eq (z, c)); z; Not c], [], []);
                            (resi3, ResoAST, [z; Not c], [eqp1i1; p3], [])],
                           [resi3]) in
                       (* 4. Generate ~(x = a), x, ~a by eqp1 and resolve it with x = a to get x, ~a *)
                       let xnota, xnotai = 
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i2 = generate_id () in
                          let resi4 = generate_id () in
                          ([(eqp1i2, Equp1AST, [Not (Eq (x, a)); x; Not a], [], []);
                            (resi4, ResoAST, [x; Not a], [eqp1i2; p1], [])],
                           [resi4]) in
                       (* 5. Resolve 3., ite x y z, x, ~z by iten1, ~(ite a b c), a, c by itep1, ite x y z = ite a b c, ~(ite x y z), ~(ite a b c) by
                             eqn1, 2., and 4. to get ite x y z = ite a b c, x *)
                       let iten1i2 = generate_id () in
                       let itep1i2 = generate_id () in
                       let eqn1i1 = generate_id () in
                       let resi5 = generate_id () in
                       (* 6. Generate ~(x = a), ~x, a by eqp2 and resolve it with x = a to get ~x, a *)
                       let notxa, notxai =
                        if x = a then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i2 = generate_id () in
                          let resi6 = generate_id () in
                          ([(eqp2i2, Equp2AST, [Not (Eq (x, a)); Not x; a], [], []);
                            (resi6, ResoAST, [Not x; a], [eqp2i2; p1], [])],
                           [resi6]) in
                       (* 7. Resolve 6. and 5. to get ite x y z = ite a b c, a *)
                       let eqa, eqai1, eqai2 =
                        if x = a then [], [], resi5 (* this derivation is unnecessary and unsound for refl equality, except in one place where it is replaced by derivation resi5 *)
                        else
                          let resi7 = generate_id () in
                          ([(resi7, ResoAST, [eq; a], notxai @ [resi5], [])],
                           [resi7],
                           resi7) in
                       (* 8. Generate ~(y = b), y, ~b by eqp1 amd resolve it with y = b to get y, ~b. *)
                       let ynotb, ynotbi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp1i3 = generate_id () in
                          let resi8 = generate_id () in
                          ([(eqp1i3, Equp1AST, [Not (Eq (y, b)); y; Not b], [], []);
                            (resi8, ResoAST, [y; Not b], [eqp1i3; p2], [])],
                           [resi8]) in
                       (* 9. Resolve 8., ~(ite a b c), ~a, b by itep2, ite x y z, ~x, ~y by iten2, ite x y z = ite a b c, ite x y z, ite a b c by eqn2 (reuse from 2.), 
                             7., and 5. to get ite x y z = ite a b c, ite x y z *)
                       let itep2i1 = generate_id () in
                       let iten2i1 = generate_id () in
                       let resi9 = generate_id () in
                       (* 10. Generate ite x y z = ite a b c, ~(ite x y z), ~(ite a b c) by eqn1 (reuse from 5.) and resolve it with 9. to get 
                              ite x y z = ite a b c, ~(ite a b c) *)
                       let resi10 = generate_id () in
                       (* 11. Generate ~(ite x y z), ~x, y by itep2, 9. and 5. to get ite x y z = ite a b c, y *)
                       let itep2i2 = generate_id () in
                       let resi11 = generate_id () in
                       (* 12. Generate ite a b c, ~a, ~b by iten2 and resolve it with 10. and 7. to get ite x y z = ite a b c, ~b *)
                       let iten2i2 = generate_id () in
                       let resi12 = generate_id () in
                       (* 13. Generate ~(y = b), ~y, b by eqp2 and resolve it with y = b to get ~y, b *)
                       let notyb, notybi =
                        if y = b then [], [] (* this derivation is unnecessary and unsound for refl equality *)
                        else
                          let eqp2i3 = generate_id () in
                          let resi13 = generate_id () in
                          ([(eqp2i3, Equp2AST, [Not (Eq (y, b)); Not y; b], [], []);
                            (resi13, ResoAST, [Not y; b], [eqp2i3; p2], [])],
                           [resi13]) in
                       process_cong_aux ((((i, ResoAST, [eq], notybi @ [resi11; resi12], [])) :: ((List.rev_append notyb ((((resi12, ResoAST, [eq; Not b], [iten2i2; resi10; eqai2], [])) :: ((((iten2i2, Iten2AST, [iteabc; Not a; Not b], [], [])) :: ((((resi11, ResoAST, [eq; y], [itep2i2; resi9; resi5], [])) :: ((((itep2i2, Itep2AST, [Not itexyz; Not x; y], [], [])) :: ((((resi10, ResoAST, [eq; Not iteabc], [eqn1i1; resi9], [])) :: ((((resi9, ResoAST, [eq; itexyz], ynotbi @ [itep2i1; iten2i1; eqn2i1] @ eqai1 @ [resi5], [])) :: ((((iten2i1, Iten2AST, [itexyz; Not x; Not y], [], [])) :: ((((itep2i1, Itep2AST, [Not iteabc; Not a; b], [], [])) :: ((List.rev_append ynotb ((List.rev_append eqa ((List.rev_append notxa ((((resi5, ResoAST, [eq; x], znotci @ [iten1i2; itep1i2; eqn1i1; resi2] @ xnotai, [])) :: ((((eqn1i1, Equn1AST, [eq; Not itexyz; Not iteabc], [], [])) :: ((((itep1i2, Itep1AST, [Not iteabc; a; c], [], [])) :: ((((iten1i2, Iten1AST, [itexyz; x; Not z], [], [])) :: ((List.rev_append xnota ((List.rev_append znotc ((((resi2, ResoAST, [eq; iteabc; x; a], notzci @ [itep1i1; iten1i1; eqn2i1], [])) :: ((((eqn2i1, Equn2AST, [eq; itexyz; iteabc], [], [])) :: ((((iten1i1, Iten1AST, [iteabc; a; Not c], [], [])) :: ((((itep1i1, Itep1AST, [Not itexyz; x; z], [], [])) :: ((List.rev_append notzc ((List.rev_append imp (acc))))))))))))))))))))))))))))))))))))))))))))))))))) t cog
                     (* not predicate
                         -----
                         x = a
                        --------cong
                         ~x = ~a

                        Encoding
                        ========
                        -----  ---------------eqp2                       -----   ---------------eqp1
                        x = a  ~(x = a), ~a, x                           x = a   ~(x = a), ~x, a      
                        -----------------------res  ---------------eqn2  ------------------------res    --------------eqn1
                               ~a, x                ~x = ~a, ~x, ~a              ~x, a                 ~x = ~a, x, a     
                               ------------------------------------res          -------------------------------------res
                                            ~a, ~x = ~a                                       a, ~x = ~a
                                            ------------------------------------------------------------res
                                                                        ~x = ~a                  
                     *)
                     | Eq (Not x, Not a) ->
                        (* Given `~x = ~a` in the conclusion, *)
                        (* 1. generate `~(x = a), ~x, a` by `eqp1` and resolve it with `x = a`, to get `~x, a` *)
                        let eqp1i = generate_id () in
                        let resi1 = generate_id () in
                        let pxa = (match (try (List.hd ptuples) with | Failure _ -> raise (Debug 
                                          ("| process_cong: no premises found in cong over negation case at id "^i^" |"))) with
                                 | (pid, _) -> pid) in
                        (* 2. generate `~x = ~a, x, a` by `eqn1` *)
                        let eqn1i = generate_id () in
                        (* 3. resolve 1. and 2. to get `a, ~x = ~a` *)
                        let resi2 = generate_id () in
                        (* 4. generate `~(x = a), ~a, x` by `eqp2` and resolve it with `x = a`, to get `~a`, x` *)
                        let eqp2i = generate_id () in
                        let resi3 = generate_id () in
                        (* 5. generate `~x = ~a, ~x, ~a` by `eqn2` *)
                        let eqn2i = generate_id () in
                        (* 6. resolve 4. and 5. to get `~a, ~x = ~a` *)
                        let resi4 = generate_id () in
                        let eqxa = Eq (x, a) in
                        process_cong_aux ((((i, ResoAST, [eq], [resi2; resi4], [])) :: ((((resi4, ResoAST, [eq; Not a], [resi3; eqn2i], [])) :: ((((eqn2i, Equn2AST, [eq; Not x; Not a], [], [])) :: ((((resi3, ResoAST, [Not a; x], [eqp2i; pxa], [])) :: ((((eqp2i, Equp2AST, [Not eqxa; Not a; x], [], [])) :: ((((resi2, ResoAST, [eq; a], [resi1; eqn1i], [])) :: ((((eqn1i, Equn1AST, [eq; x; a], [], [])) :: ((((resi1, ResoAST, [Not x; a], [eqp1i; pxa], [])) :: ((((eqp1i, Equp1AST, [Not eqxa; Not x; a], [], [])) :: ((List.rev_append imp (acc))))))))))))))))))))) t cog
                     (* User-defined predicates, predicates over non-bool connectives (ex: <), etc. *)
                     | _ ->
                        (*
                           Convert a proof of the form:
                           ...
                           x = a              y = b
                           ------------------------cong
                               P(x, y) = P(a, b)

                           to:
                              (1)                                    (2)                  (3)                                     (4)
                           ------------------------------------------------res        -------------------------------------------------res
                           ~(x = a), ~(y = b), P(a, b), (P(x, y) = P(a, b))           ~(x = a), ~(y = b), ~P(a, b), (P(x, y) = P(a, b))      x = a    y = b
                           ---------------------------------------------------------------------------------------------------------------------------------res
                                                                                    P(x, y) = P(a, b)
                           where:
                           -------------------------------------eqcongp
                           ~(x = a), ~(y = b), ~P(x, y), P(a, b)     --(1)
                           -------------------------------------eqn2
                           (P(x, y) = P(a, b)), P(x, y), P(a, b)      --(2)
                           -------------------------------------eqcongp
                           ~(x = a), ~(y = b), ~P(a, b), P(x, y)     --(3)
                           ---------------------------------------eqn1
                           (P(x, y) = P(a, b)), ~P(x, y), ~P(a, b)    --(4) 
                        *)
                        let eqcpi1 = generate_id () in
                        let eqcpi2 = generate_id () in
                        let eqn2i = generate_id () in
                        let eqn1i = generate_id () in
                        let resi1 = generate_id () in
                        let resi2 = generate_id () in
                        (* variables for the target equality and the predicates it equates *)
                        let (p1, p2) = (match conc with
                                        | Eq (x, y) -> (x, y)
                                        | _ -> assert false) in
                          process_cong_aux ((((i, ResoAST, [conc], resi1 :: resi2 :: pids, [])) :: ((((resi2, ResoAST, (prem_negs @ [conc; Not p2]), [eqcpi2; eqn1i], [])) :: ((((eqn1i, Equn1AST, [conc; Not p1; Not p2], [], [])) :: ((((eqcpi2, EqcpAST, (prem_negs @ [Not p2; p1]), [], [])) :: ((((resi1, ResoAST, (prem_negs @ [conc; p2]), [eqcpi1; eqn2i], [])) :: ((((eqn2i, Equn2AST, [conc; p1; p2], [], [])) :: ((((eqcpi1, EqcpAST, (prem_negs @ [Not p1; p2]), [], [])) :: ((List.rev_append imp (acc))))))))))))))))) t cog)
                else
                  raise (Debug ("| process_cong: expecting head of clause to be either an equality or an iff at id "^i^" |")))
          | _ -> raise (Debug ("| process_cong: expecting clause to have one literal at id "^i^" |")))
    | (i, SubproofAST subcl, cl, p, a) :: t -> let subcl' = process_cong_aux [] subcl cog in
      process_cong_aux ((((i, SubproofAST subcl', cl, p, a)) :: (acc))) t cog
    | (i, r, cl, p, a) :: t -> (* This is necessary to add the shared terms to the hash tables *)
                               let _ = try process_cl cl with
                                       | Form.NotWellTyped frm -> raise (Debug ("| process_cong: formula "^
                                          (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
                                       | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
                               process_cong_aux ((((i, r, cl, p, a)) :: (acc))) t cog
    | [] -> List.rev acc
    in process_cong_aux [] c c


(* => Transformation Step: Remove occurrences of the trans rule using other rules 
      including eq_transitive, reso *)
(*let rec last (l : 'a list) : 'a =
  match l with
  | [] -> raise (Debug ("| last: trying to find the last element of an empty list |"))
  | [x] -> x
  | h :: t -> last t
let rec allbutlast (l : 'a list) : 'a =
  match List.rev l with
  | [] -> []
  | h :: tl -> List.rev tl*)
let process_trans (c : certif) : certif =
  let rec process_trans_aux (acc : certif) (c : certif) (cog : certif) : certif =
    match c with
     | (i, TransAST, cl, p, a) :: t ->
        (* To differentiate between the formula and term case, we need to process
           the clause because we treat equality and iff as the same at the AST level *)
        let c' = try process_cl cl with
           | Form.NotWellTyped frm -> raise (Debug ("| process_trans: formula "^
              (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
           | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
        (match c' with
          | l :: _ ->
             (* get negation of premises and terms for any implicit equality *)
             let prem_negs = List.map (fun x -> (match (get_cl x cog) with
                                                 | Some x' -> (try Not (List.find (fun y -> match (get_expr y) with
                                                                             | Eq _ -> true
                                                                             | _ -> false) x') with
                                                             | Not_found -> raise (Debug ("| process_trans: premise "^x^" to cong has no equalities |")))
                                                 | None -> raise (Debug ("| process_trans: can't fetch premises to trans at id "^i^" |")))) p in
             (* transitivity over terms *)
             if is_eq l then
               (*
                  Convert a proof of the form:
                  ...
                  a = b    b = c    c = d
                  -----------------------trans
                           a = d
                           
                  to:
                  ...
                  -----------------------------------eqtrans
                  ~(a = b), ~(b = c), ~(c = d), a = d         a = b    b = c    c = d
                  -------------------------------------------------------------------res
                                                  a = d
               *)
               let eqti = generate_id () in
               process_trans_aux
                 ((i, ResoAST, cl, eqti :: p, []) ::
                  (eqti, EqtrAST, prem_negs @ cl, [], []) :: acc) t cog
             (* transitivity over formulas *)
             else if is_iff l then
               (* trans over single premise can occur if all other premises have been eliminated, 
                  e.g., by notnot elimination *)
               if List.length p = 1 then
                 let phd = (try (List.hd p) with | Failure _ -> raise (Debug 
                              ("| process_trans : no premise to trans found at id "^i^" |"))) in
                 let prem = (match (get_cl phd cog) with
                             | Some x -> x
                             | None -> raise (Debug ("| process_trans: can't fetch premise to trans at id "^i^" |"))) in
                 process_trans_aux ((i, ResoAST, prem, p, []) :: acc) t cog
               else
                 (*
                    Convert a proof of the form:
                    -----  -----
                    a = b  b = c
                    ------------trans
                        a = c
  
                    to one of the form:
                    (1)   (2)
                    ---------res
                      a = c
                    where (1) and (2) are derived as:
                    ---------------eqp1  -----     ---------------eqp1  -----
                    ~(a = b), a, ~b      a = b     ~(b = c), b, ~c      b = c
                    --------------------------res  --------------------------res 
                               a, ~b                          b, ~c
                               ------------------------------------res    -----------eqn2
                                               a, ~c                      a = c, a, c
                                               --------------------------------------res
                                                              a = c, a   ---(1)
  
                    ---------------eqp2  -----      ---------------eqp2  -----
                    ~(b = c), ~b, c      b = c      ~(a = b), ~a, b      a = b
                    --------------------------res  --------------------------res
                               ~b, c                          ~a, b
                               ------------------------------------res    -------------eqn1
                                               ~a, c                      a = c, ~a, ~c
                                               ----------------------------------------res
                                                              a = c, ~a   ---(2)   
                 *)
                 (* p, the list of premise ids is turned into p'', a list of tuples of the form (premiseID, (x, y)) 
                    where the premise is `x = y` *)
                 let p'' = List.map (fun x -> match get_cl x cog with
                         | Some x' -> let x'hd = (try (List.hd x') with | Failure _ -> raise 
                                                   (Debug ("| process_trans: premise "^x^" returns an empty clause in id "^i^" |"))) in
                                      let x', y' = (match (get_expr x'hd) with
                                                   | Eq (x'', y'') -> (x'', y'')
                                                   | _ -> raise (Debug ("| process_trans: expecting premise of trans to be iff at id "^i^" |"))) in
                                      (x, (x', y'))
                         | None -> raise (Debug ("| process_trans: can't fetch premises to `and` at id "^i^" |"))) p in
                 let eq = (try (List.hd cl) with | Failure _ -> 
                           raise (Debug ("| process_trans: clause produced by trans is empty at id "^i^" |"))) in
                 let x1, xn = (match (get_expr eq) with
                              | Eq (x', y') -> x', y'
                              | _ -> raise (Debug ("| process_trans: expecting premise of trans to be iff at id "^i^" |"))) in
                 (* Reorder premise equalities from p'' to account for any implicit symmetries, a boolean value is set to true if the equality has been reordered *)
                 let _, p' = List.fold_left 
                  (fun (t, l) (pid, (px, py)) ->
                    if t = px then 
                      (py,
                       (pid, (px, py), false) :: l)
                    else if t = py then
                      (px,
                       (pid, (py, px), true) :: l)
                    else 
                      raise (Debug ("| process_trans: failing to find transitive equality in premises at id "^i^" |"))) 
                  (x1, []) p'' in
                 (* Given conclusion `x1 = xn` and premises `x1 = x2, ..., xn-1 = xn`, *)
                 (* 1. For each premise `x = y`, generate `~(x = y), x, ~y` by `eqp1` and resolve it with 
                       `x = y` to get `x, ~y` *)
                 let eqp1is, eqp1s = List.fold_left
                   (fun (is, r) (pid, (px, py), reord) ->
                     (* Skip the premise if it is an equality (modulo double negation) *)
                     if eq_mod_dneg_symm px py then (is, r)
                     else
                      let i' = generate_id () in
                      let eqpi = generate_id () in
                      let eqstep = 
                       if reord then (eqpi, Equp2AST, [Not (Eq (py, px)); py; Not px], [], []) 
                       else (eqpi, Equp1AST, [Not (Eq (px, py)); px; Not py], [], []) in
                      (i' :: is,
                       eqstep :: (i', ResoAST, [px; Not py], [eqpi; pid], []) :: r))
                   ([], []) p' in
                 (* 2. Resolve all clauses from 1. to get `x1, ~xn` *)
                 let resi1 = generate_id () in
                 (* 3. Generate `x1 = xn, x1, xn` by `eqn2` *)
                 let eqn2i = generate_id () in
                 (* 4. Resolve 2. and 3. to get `x1 = xn, x1`. *)
                 let resi2 = generate_id () in
                 (* 5. For each premise `x = y`, generate `~(x = y), ~x, y` by `eqp2` and resolve it with 
                       `x = y` to get `~x, y` *)
                 let eqp2is, eqp2s = List.fold_left
                   (fun (is, r) (pid, (px, py), reord) ->
                     (* Skip the premise if it is an equality (modulo double negation) *)
                     if eq_mod_dneg_symm px py then (is, r)
                     else
                      let i' = generate_id () in
                      let eqpi = generate_id () in
                      let eqstep =
                       if reord then (eqpi, Equp1AST, [Not (Eq (py, px)); Not py; px], [], [])
                       else (eqpi, Equp2AST, [Not (Eq (px, py)); Not px; py], [], []) in
                      (i' :: is,
                       eqstep :: (i', ResoAST, [Not px; py], [eqpi; pid], []) :: r))
                   ([], []) p' in
                 (* 6. Resolve all clauses from 5. to get `~x1, xn` *)
                 let resi3 = generate_id () in
                 (* 7. Generate `x1 = xn, ~x1, ~xn` by `eqn1` *)
                 let eqn1i = generate_id () in
                 (* 8. Resolve 6. and 7. to get `x1 = xn, ~x1`. *)
                 let resi4 = generate_id () in
                 (* 9. Resolve 4. and 8. to get `x1 = xn` *)
                 let prefix =
                   eqp1s @
                   ((resi1, ResoAST, [x1; Not xn], eqp1is, []) ::
                    (eqn2i, Equn2AST, [eq; x1; xn], [], []) ::
                    (resi2, ResoAST, [eq; x1], [resi1; eqn2i], []) :: eqp2s) @
                   [(resi3, ResoAST, [Not x1; xn], eqp2is, []);
                    (eqn1i, Equn1AST, [eq; Not x1; Not xn], [], []);
                    (resi4, ResoAST, [eq; Not x1], [resi3; eqn1i], []);
                    (i, ResoAST, [eq], [resi2; resi4], [])] in
                 process_trans_aux (List.rev_append prefix acc) t cog
             else
               raise (Debug ("| process_trans: expecting head of clause to be either an equality or an iff at id "^i^" |"))
          | _ -> raise (Debug ("| process_trans: expecting clause to have one literal at id "^i^" |")))
     | (i, ReflAST, cl, p, a) :: t -> 
        (* To differentiate between the formula and term case, we need to process
           the clause because we treat equality and iff as the same at the AST level *)
        let c' = try process_cl cl with
           | Form.NotWellTyped frm -> raise (Debug ("| process_trans: in refl rule, formula "^
              (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
           | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
        (match c' with
          (* We need to encode the formula case, the checker can handle the term case *)
          | l :: _ when is_iff l ->
             (* Convert:
                --------refl
                 x = x
                to:
                ---------eqn1  ---------eqn2
                x = x, ~x       x = x, x
                ------------------------res
                           x = x
             *)
             (match cl with
             | [Eq (x, y) as eq] when x = y ->
                let eqn1i = generate_id () in
                let eqn2i = generate_id () in
                process_trans_aux
                  ((i, ResoAST, [eq], [eqn1i; eqn2i], []) ::
                   (eqn2i, Equn2AST, [eq; x], [], []) ::
                   (eqn1i, Equn1AST, [eq; Not x], [], []) :: acc) t cog
             | _ -> raise (Debug ("| process_trans: expecting clause for refl to be a singleton iff at id "^i^" |")))
          | _ -> process_trans_aux ((i, ReflAST, cl, p, a) :: acc) t cog)
     | (i, SubproofAST subcl, cl, p, a) :: t ->
       let subcl' = process_trans_aux [] subcl cog in
       process_trans_aux ((i, SubproofAST subcl', cl, p, a) :: acc) t cog
     | h :: t -> process_trans_aux (h :: acc) t cog
     | [] -> List.rev acc
   in process_trans_aux [] c c


(* => Transformation Step: Add index as argument to projection steps *)
(* SMTCoq requires projection rules and, not_or, or_neg, and_pos to specify an integer argument specifying the 
   term to project. Alethe doesn't specify the projection for these rules. This transformation searches the clause for the projection and adds it as an argument *)
let process_proj (c: certif): certif =
  let rec aux (acc: certif) (c: certif) (cog: certif) : certif =
    match c with
    | (i, AndAST, cl, p, a) :: tl when a = [] ->
        let p' = List.map (fun x -> (match get_cl x cog with
                           | Some x' -> let x'hd = (try (List.hd x') with | Failure _ -> raise
                                         (Debug ("| process_proj: premise "^x^" is an empty clause at id "^i^" |"))) in
                                        x'hd
                           | None -> raise (Debug ("| process_proj: can't fetch premises to `and` at id "^i^" |"))))
                 p in
        (match (get_expr (try (List.hd p') with | Failure _ ->
                          raise (Debug ("| process_proj: and rule has no premises at id "^i^" |")))),
               (get_expr (try (List.hd cl) with | Failure _ ->
                raise (Debug ("| process_proj: clause produced by and is empty at id "^i^" |"))))
         with
        | And ts, x ->
            let i' = try findi (term_eq x) ts with
                     | Debug s -> raise (Debug ("| process_proj: fails at id "
                        ^i^" |"^s)) in
              aux ((i, AndAST, cl, p, [(string_of_int i')]) :: acc) tl cog
        | _, _ -> raise (Debug ("| process_proj: expecting premise to be an `and` at id "
                         ^i^" |")))
    | (i, NorAST, cl, p, a) :: tl when a = [] ->
        let p' = List.map (fun x -> match get_cl x cog with
                           | Some x' -> let x'hd = (try (List.hd x') with | Failure _ -> raise
                                         (Debug ("| process_proj: premise "^x^" is an empty clause at id "^i^" |"))) in
                                        x'hd
                           | None -> raise (Debug ("| process_proj: can't fetch premises to `or` at id "^i^" |")))
                 p in
        (match (get_expr (try (List.hd p') with | Failure _ ->
                         raise (Debug ("| process_proj: not_or rule has no premises at id "^i^" |")))),
               (get_expr (try (List.hd cl) with | Failure _ ->
                         raise (Debug ("| process_proj: clause produced by not_or is empty at id "^i^" |")))) with
        | Not (Or ts), Not x ->
            let i' = try findi (term_eq x) ts with
                     | Debug s -> raise (Debug ("| process_proj: fails at id "^i^" |"^s)) in
              aux ((i, NorAST, cl, p, [(string_of_int i')]) :: acc) tl cog
        | _, _ -> raise (Debug ("| process_proj: expecting premise to be a `not or` at id "
                  ^i^" |")))
    | (i, OrnAST, cl, p, a) :: tl when a = [] ->
        (match get_expr (List.nth cl 0), get_expr (List.nth cl 1) with
        | Or ts, Not x ->
            let i' = try findi (term_eq x) ts with
                     | Debug s -> raise (Debug ("| process_proj: fails at id "^i^" |"^s)) in
              aux ((i, OrnAST, cl, p, [(string_of_int i')]) :: acc) tl cog
        | _, _ -> raise (Debug
                  ("| process_proj: expecting clause with `or` and `not` at id "^i^" |")))
    | (i, AndpAST, cl, p, a) :: tl when a = [] ->
        (match get_expr (List.nth cl 0), get_expr (List.nth cl 1) with
        | Not (And ts), x ->
            let i' = try findi (term_eq x) ts with
                     | Debug s -> raise (Debug ("| process_proj: fails at id "^i^" |"^s)) in
              aux ((i, AndpAST, cl, p, [(string_of_int i')]) :: acc) tl cog
        |  _, _ -> raise (Debug ("| process_proj: expecting clause with `not and` and projection at id "
                   ^i^" |")))
    | (i, SubproofAST subcl, cl, p, a) :: tl ->
        aux ((i, SubproofAST (aux [] subcl cog), cl, p, a) :: acc) tl cog
    | ircpa :: tl -> aux (ircpa :: acc) tl cog
    | [] -> List.rev acc
  in aux [] c c


(* => Transformation Step: Flatten subproofs *)
(* TODO: Add projection arguments in the flattening, so the projections transformation
   can be done before this one *)
(* TODO: Don't forget to flatten subproofs within subproofs!!! *)
(*
      Pi_1                                                Pi_1
...                                     ...
-------------------                     -----------------------------------------and_neg
| [H1], ..., [Hn] |                       [H1 ^ ... ^ Hn ^ ~G, ~H1, ..., Hn, G]
|      Pi_2       |                     ...
|        G        |                     Pi_3'
-------------------           ----->    ...                        -------------------------and_pos
 [~H1, ..., ~Hn, G] --(1)               H1 ^ ... ^ Hn ^ ~G --(2)   ~(H1 ^ ... ^ Hn ^ ~G), H1
...                                     -----------------------------------------------res              ---    ------------------(2)   -------------------------and_pos
      Pi_3                                                     | H1                             ...     Hn |   H1 ^ ... ^ Hn ^ ~G      ~(H1 ^ ... ^ Hn ^ ~G), ~G
...                                                            |                    Pi_2                   |   -------------------------------------------------res
       []                                                      |                     G                     |                         ~G
                                                                                    ---------------------------------------------------res
                                                                                                            []
where        
 - Pi_3' replaces every step in Pi_3 that directly or indirectly uses (1), so that the result 
   naturally produces `(original result) v (H1 ^ ... ^ Hn ^ ~G)`
 - H2 to Hn are derived similar to H1 (and G) from (2)
*)

(* Function that takes a certif, a list of id pairs, and 
   performs id substitution in the certif *)
let rec subst_id (c : certif) (subst : id * id) : certif =
  match c, subst with
  | (i1, r, cl, p, a) :: tl, (i2, i3) ->
      (* Replace premises with their substitution *)
      let p' = if (List.exists ((=) i2) p) then
        (List.map (fun x -> if x = i2 then i3 else x) p)
      else p in
      (i1, r, cl, p', a) :: subst_id tl subst
  | [], _ -> []
let rec subst_ids (c : certif) (subst : (id * id) list) : certif =
  match subst with
  | h :: t -> subst_ids (subst_id c h) t
  | [] -> c

(* cids stores a list of ids l with id i, if all of l are chained to i *)
let cids : (id, id list) Hashtbl.t = Hashtbl.create 17
let get_cids i =
  try Hashtbl.find cids i
  with | Not_found -> []
let add_cid (i : id) (ci : id) = Hashtbl.add cids i (ci :: (get_cids i))
let clear_cids () = Hashtbl.clear cids

(* Replace every derivation R, to derive (H1 ^ ... ^ Hn ^ ~G) v R if it 
  (in)directly uses andn_id as a premise *)
let extend_cl_aux (r : rule) (p : params) (a : args) (pi3 : certif) : rule * clause =
  let pi3hd = (try (List.hd p) with | Failure _ -> raise (Debug ("| extend_cl_aux: no premises to rule |"))) in
  let premise_hd = match get_cl pi3hd pi3 with
                   | Some cl -> get_expr (List.hd cl)
                   | None -> raise (Debug ("| extend_cl_aux: rule "^(string_of_rule r)^" has no premise"^" |")) in
  match r, premise_hd with
  | NandAST, Not (And xs) -> (AndnAST, And xs :: (List.map (fun x -> Not x) xs))
  | OrAST, Or xs -> (OrpAST, Not (Or xs) :: xs)
  | ImpAST, Imp xs -> (ImppAST, [Not (Imp xs); Not (List.nth xs 0); List.nth xs 1])
  | Xor1AST, Xor xs -> (Xorp1AST, Not (Xor xs) :: xs)
  | Nxor1AST, Not (Xor xs) -> (Xorn1AST, [Xor xs; List.nth xs 0; Not (List.nth xs 1)])
  | Ite1AST, Ite xs -> (Itep1AST, [Not (Ite xs); List.nth xs 0; List.nth xs 2])
  | Nite1AST, Not (Ite xs) -> (Iten1AST, [Ite xs; List.nth xs 0; Not (List.nth xs 2)])
  | Xor2AST, Xor xs -> (Xorp2AST, Not (Xor xs) :: (List.map (fun x -> Not x) xs))
  | Nxor2AST, Not (Xor xs) -> (Xorn2AST, [Xor xs; Not (List.nth xs 0); Not (List.nth xs 1)])
  | Ite2AST, Ite xs -> (Itep2AST, [Not (Ite xs); Not (List.nth xs 0); List.nth xs 1])
  | Nite2AST, Not (Ite xs) -> (Iten2AST, [Ite xs; Not (List.nth xs 0); Not (List.nth xs 1)])
  | Equ1AST, Eq (x, y) -> (Equp2AST, [Not (Eq (x, y)); Not x; y])
  | Nequ1AST, Not (Eq (x, y)) -> (Equn2AST, [Eq (x, y); x;y])
  | Equ2AST, Eq (x, y) -> (Equp1AST, [Not (Eq (x, y)); x; Not y])
  | Nequ2AST, Not (Eq (x, y)) -> (Equn1AST, [Eq (x, y); Not x; Not y])
  | AndAST, And xs -> 
      let ahd = try (List.hd a) with | Failure _ -> raise (Debug ("| extend_cl_aux: no args to `and` rule |")) in
      let n = int_of_string ahd in
      (AndpAST, [Not (And xs); List.nth xs n])
  | NorAST, Not (Or xs) -> 
      let ahd = try (List.hd a) with | Failure _ -> raise (Debug ("| extend_cl_aux: no args to `not_or` rule |")) in
      let n = int_of_string ahd in
      (OrnAST, [Or xs; List.nth xs n])
  | Nimp1AST, Not (Imp xs) -> (Impn1AST, [Imp xs; List.nth xs 0])
  | Nimp2AST, Not (Imp xs) -> (Impn2AST, [Imp xs; Not (List.nth xs 1)])
  | r, t -> raise (Debug ("| extend_cl_aux: unexpected rule "^(string_of_rule r)^
                        " to extend_cl, or (head of) premise "^(string_of_term t)^" to the rule at id "^pi3hd^" |"))
let extend_cl (andn_id : id) (residue : term) (pi3 : certif) (pi3og : certif): certif =
  let rec aux (acc : certif) (pi3 : certif) : certif =
    match pi3 with
    | (i, r, cl, p, a) :: tl when
        (* Resolution/weaken that directly uses andn_id *)
        (r = ResoAST || r = ThresoAST || r = WeakenAST)
                &&
        ((List.mem andn_id p)
                ||
        (* Resolution that indirectly uses andn_id *)
        (List.exists (fun x -> List.mem x (get_cids andn_id)) p)) ->
          add_cid andn_id i;
          aux ((i, r, residue :: cl, p, a) :: acc) tl
    (* Change ImmBuilddef/ImmBuilddef2/ImmBuildProj rules that use andn_id. For example, not_and:
    ---------(andn_id)                                               ----------------and_neg
     ~(x ^ y)            --->    ~(x ^ y), (H1 ^ ... ^ Hn ^ ~G)      (x ^ y), ~x, ~y  --(1)
    ----------not_and            -----------------------------------------------------res
      ~x, ~y                                ~x, ~y, (H1 ^ ... ^ Hn ^ ~G)  --(2)
    *)
    | (i, r, cl, p, a) :: tl when
        (match r with
         | NandAST | OrAST | ImpAST | Xor1AST | Nxor1AST | Ite1AST | Nite1AST | Xor2AST
         | Nxor2AST | Ite2AST | Nite2AST | Equ1AST | Nequ1AST | Equ2AST | Nequ2AST
         | AndAST | NorAST | Nimp1AST | Nimp2AST -> true
         | _ -> false)
                &&
        (* ImmBuilddef(2)/ImmBuildProj that directly uses andn_id *)
        ((List.mem andn_id p)
                ||
        (* ImmBuilddef(2)/ImmBuildProj that indirectly uses andn_id *)
        (List.exists (fun x -> List.mem x (get_cids andn_id)) p)) ->
          add_cid andn_id i;
          let rul, claus = try extend_cl_aux r p a pi3og with
                           | Debug s -> raise (Debug ("| extend_cl : failed at id "^i^" |"^s)) in
          let taut_id = generate_id () in
          aux ((i, ResoAST, (residue :: List.tl claus), taut_id :: p, []) ::  (* (2) *)
               (taut_id, rul, claus, [], a) :: acc) tl                       (* (1) *)
    | hd :: tl -> aux (hd :: acc) tl
    | [] -> List.rev acc
  in aux [] pi3
let process_subproof_aux (andn_id : id) (new_h_ids : id list) (g_id : id) (pi2 : certif ) (pi3 : certif) (not_hs : term list) (g : term) : certif =
  (* Get first step of the rest of the proof after the subproof *)
  let revpi3hd = try (List.hd (List.rev pi3)) with | Failure _ -> raise (Debug 
               ("| process_subproof_aux: subproof step is the last step of the proof, this is unexpected |")) in
  let (andi, andc) = match revpi3hd with
                     | (i, _, c, _, _) -> (i, c) in
  (* We will have an andp step for each of the hypotheses in the subproof, plus one for the conclusion *)
  let andpgi = generate_id () in
  let notg_id = generate_id () in
  (* Replace the discharge step proving (~H1, ..., ~Hn, H) by a derivation of H1 ^ ... ^ Hn ^ ~G, ~H1, ..., ~Hn, G by andn*)
  let hs = List.map (fun x -> match get_expr x with
                    | Not y -> y
                    | _ -> raise (Debug ("| process_subproof_aux: expecting clause derived at "^andn_id^" to have n-1 negated literals in its n literals, out of its n literals |"))) not_hs in
  let residue_args = (hs @ [Not g]) in                     
  let residue = And residue_args in                                        
  let andncl = (residue :: not_hs) @ [g] in
  (* Derivations of H1, ..., Hn and the IDs of steps that derive each hypothesis *)
  let h_ders, andpis = List.fold_left2 (fun (der, is) hi h ->
                                let andpi = generate_id () in
                                let andpcl = [Not residue; h] in
                                let argno = try findi (term_eq h) residue_args with
                                  | Debug s -> raise (Debug ("| process_subproof_aux: can't find projection within andn at id "^andn_id^" |"^s)) in
                                ((andpi, AndpAST, andpcl, [], [string_of_int argno]) :: 
                                 (hi, ResoAST, [h], [andi; andpi], []) :: der, andpi :: is)) ([], []) new_h_ids hs in
  let pi3' = extend_cl andn_id residue pi3 ((andn_id, AndnAST, andncl, [], []) :: pi3) in
  let argno = try findi (term_eq (Not g)) residue_args with
    | Debug s -> raise (Debug ("| process_subproof_aux: can't find projection of `~g` within andn at id "^andn_id^" |"^s)) in
  ((andn_id, AndnAST, andncl, [], []) ::
    pi3') @
  h_ders @ pi2 @
  (* derivation of ~G *)
  [(andpgi, AndpAST, [Not residue; Not g], [], [string_of_int argno]);
   (notg_id, ResoAST, Not g :: andc, [andi; andpgi], []); (* derive ~G, plus any residual clause particular to this proof *)
   (generate_id (), ResoAST, andc, [g_id; notg_id], [])] (* derive the empty clause, plus any residual clause particular to this proof *)

(* hoist_nested_subproofs eliminates all nested subproofs by moving a nested subproof outside
   to be a sibling of the parent proof. *) 
(* ASSUMPTION: subproofs don't access any steps from outside the subproof. If they did, then this 
   would break our code *)
let rec hoist_nested_subproofs (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, SubproofAST cert, cl, p, a) :: tl ->
        let cert' = hoist_nested_subproofs cert in
        let nested, flat = List.partition (fun (_, r, _, _, _) ->
          match r with SubproofAST _ -> true | _ -> false) cert' in
        aux ((i, SubproofAST flat, cl, p, a) :: (List.rev_append nested acc)) tl
    | h :: tl -> aux (h :: acc) tl
    | [] -> List.rev acc
  in aux [] c

let rec process_subproof (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, SubproofAST cert, cl, p, a) :: pi3' ->
        if List.length cert < 2 then
           raise (Debug ("| process_subproof: expecting length of subproof to be at least 2 steps at id "^i^" |"))
        else
           (* Function to separate assumptions from the rest of the proof *)
           let rec getAsmpRest (asmps : certif) (rest : certif) : (certif * certif) =
            (match rest with
            | (_, AssumeAST, _, _, _) as asmp :: res -> getAsmpRest (asmps @ [asmp]) res
            | l -> (asmps, l)) in
           let pi3 = process_subproof pi3' in
           (match (List.rev cert) with
           | (andn_id, DischargeAST, subcl, p', a') :: tl ->
             let asmps, subp' = getAsmpRest [] (List.rev tl) in
             (* Account for subproofs inside the subproof *)
             let subp = process_subproof subp' in
             let g_id = get_id (List.hd tl) in (* Step right before discharge, deriving conclusion of subproof *)
             let hIds_newHIds = List.map (fun x -> get_id x, generate_id ()) asmps in
             (* List.fold_left (fun (hids, newhids) x -> (get_id x) :: hids, (generate_id ()) :: newhids) ([], []) asmps *)
             let pi2 = subst_ids subp hIds_newHIds in
             let not_hs = List.rev (List.tl (List.rev subcl)) in
             let g = List.hd (List.rev subcl) in
             let _, new_h_ids = List.split hIds_newHIds in
             let result = (try process_subproof_aux andn_id new_h_ids g_id pi2 pi3 not_hs g with
                          | Debug s -> raise (Debug ("| process_subproof: failed at id "^i^" |"^s))) in
             List.rev_append acc result
           | (i', r, _, _, _) :: _ -> raise (Debug ("| process_subproof: expecting the last step of the certificate to be a discharge step at id "^i^", instead seeing "^(string_of_rule r)^" |"))
           | _ -> raise (Debug ("| process_subproof: expecting the last step of the certificate to be a discharge step at id "^i^" |")))
    | h :: tl -> aux (h :: acc) tl
    | [] -> clear_cids (); List.rev acc
  in aux [] c


(* => Transformation Step: Elaborate _simplify rules from Alethe *)
(* Each rule has multiple variants, all taking the form
   a <-> b
   To prove a <-> b:
   ---------------eqn1    -----subp      -------------eqn2  ------subp
   a <-> b, ~a, ~b        ~a, b          a <-> b, a, b      a, ~b
   --------------------------------res   ------------------------res
              a <-> b, ~a                      a <-> b, a
              -------------------------------------------res
                                 a <-> b
*)
(* This is a cool function but currently useless since the two places 
   we can use them (process_notnot and process_simpify_ltr) have many case
   specific requirements, but in the future, we may be able to generalize 
   this if we find that it will save some redundant code.
   
   remove_step p f:
   remove c, remove all steps s, such that p(s), and
   transform each step s' after s to f s s'.
   Passing s to f allows the transformation to be 
   in terms of the removed step. For example, we want
   to remove the premise corresponding to the id in s 
   from all subsequent resolutions.
   let rec remove_step (p : step -> bool)  (f : step -> step -> step option) (c : certif) : certif =
   match c with
   | s :: cert when p s -> 
       let cert' = List.filter_map (f s) cert in
       remove_step p f cert'
   | s :: cert -> s :: remove_step p f cert
   | [] -> [] *)
(* TODO: _simplify rules need to be applied to a fixpoint, we are currently not doing that. I don't imagine 
   this would be a complicated extension, but need to think about it more *) 
let simplify_to_subproof (i: id) (a2bi: id) (b2ai: id) (a: term) (b: term) (a2b: certif) (b2a: certif) : certif =
  let sp1id = generate_id () in
  let subp1 = (a2bi, AssumeAST, [a], [], []) ::
              (a2b @ 
              [(sp1id, DischargeAST, [Not a; b], [], [])]) in
  let sp2id = generate_id () in
  let subp2 = (b2ai, AssumeAST, [b], [], []) ::
              (b2a @ 
              [(sp2id, DischargeAST, [Not b; a], [], [])]) in
  let eq1i = generate_id () in
  let eq2i = generate_id () in
  let resi1 = generate_id () in
  let resi2 = generate_id () in
  [(eq1i, Equn1AST, [Eq (a, b); Not a; Not b], [], []);
   (generate_id (), SubproofAST subp1, [], [], []);
   (resi1, ResoAST, [Eq (a, b); Not a], [sp1id; eq1i], []);
   (eq2i, Equn2AST, [Eq (a, b); a; b], [], []);
   (generate_id (), SubproofAST subp2, [], [], []);
   (resi2, ResoAST, [Eq (a, b); a], [sp2id; eq2i], []);
   (i, ResoAST, [Eq (a, b)], [resi1; resi2], [])]

(* repeat x n returns list with n x's
let repeat (x : 'a) (n : int) : 'a list =
  let rec repeat' (x : 'a) (n : int) (acc : 'a list) : 'a list = 
    match n with
    | 0 -> acc
    | n -> repeat' x (n-1) (x :: acc)
  in
  repeat' x n []*)
(* returns true if the list has at least one pair of duplicates *)
let rec exists_dup (xs : 'a list) : bool =
  match xs with
  | h :: t -> if List.exists ((=) h) t then true else exists_dup t
  | [] -> false
(* Returns true if s1 is non-empty and s2 is a prefix of s1 *)
let compare_sub (s1 : string) (s2 : string) : bool =
      let l2 = String.length s2 in
      let s1' = (try (String.sub s1 0 l2) with
                | Invalid_argument s -> "") in
      if (s1' <> "") && s1' = s2 then true else false 

(* Generate the subproof for an aci_simp step
   Proves conc from asmp by reduction of an ACI 
   (associativity, commutativity, idempotency + identity), AC, or A operator
   (and, or, bvor, bvand, bvadd, bvmul, concat, binary -, +, * )
   Given that asmp is prove at asmp_id, generate_acisimp_subproof 
   returns a proof of conc from this. *)
let generate_acisimp_subproof (asmpi : id) (asmp: term) (conc : term) : certif =
  match asmp, conc with
  (*
    Given asmp x1 ^ ... ^ xn and conc x1' ^ ... ^ xn':
    Part 1: for each unique xi in conc (x1' ^ ... ^ xn'), 
    derive xi from asmp (or by true if xi is True):
    -------------asmp   --------------------andp
    x1 ^ ... ^ xn       ~(x1 ^ ... ^ xn), xi
    ----------------------------------------res
                      x1                       
    Part 2: Put them together to derive conc
    ----------------------------------andn  ---     ---
    (x1' ^ ... ^ xn'), ~x1', ..., ~xn'      x1' ... xn'
    --------------------------------------------------res
                  x1' ^ ... ^ xn' (conc)
    *)
  | And xs, And ys ->
      (* Part 1 *)
      (* Only the first occurrence of each distinct value in ys is derived *)
      let part1, part1_ids, _ = List.fold_left
        (fun (acc_proof, acc_id, seen) x ->
          if List.mem x seen then (acc_proof, acc_id, seen) else
          let seen = x :: seen in
          match x with
          | True ->
              let ti = generate_id () in
              ((ti, TrueAST, [True], [], []) :: acc_proof,
               ti :: acc_id,
               seen)
          | x when List.mem x xs ->
              let ind = string_of_int (findi (fun y -> y = x) xs) in
              let andpi = generate_id () in
              let resi = generate_id () in
              ((andpi, AndpAST, [Not asmp; x], [], [ind]) ::
               (resi, ResoAST, [x], [asmpi; andpi], []) :: acc_proof,
               resi :: acc_id,
               seen)
          | _ -> raise (Debug ("| generate_acisimp_subproof: acisimp equivalence between two ands such that one of them\
                                  contains a term that doesn't occur in the other one or isn't true |"))
        ) ([], [], []) ys in
      (* Part 2 *)
      let part2 = 
        let andni = generate_id () in
        let not_yis = List.map (fun x -> Not x) ys in
        let resi = generate_id () in
        (andni, AndnAST, And ys :: not_yis, [], []) ::
        (resi, ResoAST, [And ys], andni :: part1_ids, []) :: [] in
      part1 @ part2
  (* 
  -------------asmp   --------------------andp
  x1 ^ ... ^ xn       ~(x1 ^ ... ^ xn), xi
  ----------------------------------------reso
                      xi
  *)
  | And xs, y ->
    let ind = string_of_int (findi (fun x -> x = y) xs) in
    let andpi = generate_id () in
    let resi = generate_id () in
    (andpi, AndpAST, [Not asmp; y], [], [ind]) ::
    (resi, ResoAST, [y], [asmpi; andpi], []) :: []
  (*
  Given asmp x and conc x1' ^ ... ^ xn':
  For each xi in conc, it has to be either x or true. Resolve andn with
  either the assumption, or true or both:
  --------------------------------andn  --asmp  ----true
  x1' ^ ... ^ xn', ~x1', ..., ~xn'      x       true
  --------------------------------------------------res
                    x1' ^ ... ^ xn'
  *)
  | x, And xs ->
    let steps, ids = 
      (match List.mem True xs with
      | true -> let ti = generate_id () in
                let tstep = (ti, TrueAST, [True], [], []) in
                (match List.mem x xs with
                 | true -> [tstep], [asmpi; ti]
                 | false -> [tstep], [ti])
      | false -> (match List.mem x xs with
                  | true -> [], [asmpi]
                  | false -> raise (Debug ("| generate_acisimp_subproof: acisimp equivalence between an and and a\
                                              singleton where the singleton isn't true or one of the terms occurring\
                                              in the and |")))
      ) in
    let andni = generate_id () in
    let resi = generate_id () in
    (* Project only unique terms *)
    let andn_projs = List.fold_left 
      (fun acc x -> 
        if List.mem x acc then acc
        else x :: acc) [] xs in
    [(andni, AndnAST, And xs :: andn_projs, [], [])] @
    steps @
    [(resi, ResoAST, [And xs], andni :: ids, [])]
  (*
    Given asmp x1 v ... v xn and conc x1' v ... v xn':
    Part 1: Convert asmp from or to clause
    -------------asmp   -----------------------------orp
    x1 v ... v xn       ~(x1 v ... v xn), x1, ..., xn
    ----------------------------------------res
                  x1, ..., xn -(1)
    Part 2: For each unique xi in asmp, project it from conclusion using orn 
    (or using false) and resolve the projections out
    -----------------------orn     -----------------------orn   -----------(1)
    (x1' v ... v xn'), ~x1     ... (x1' v ... v xn'), ~xn       x1, ..., xn
    -------------------------------------------------------------------------res
                              x1' v ... v xn'
  *)
  | Or xs, Or ys ->
      (* Part 1 *)
      let orpi = generate_id () in
      let resi = generate_id () in
      let part1 = 
        (orpi, OrpAST, Not asmp :: xs, [], []) ::
        (resi, ResoAST, xs, [asmpi; orpi], []) :: [] in
      (* Part 2 *)
      let part2, part2_ids, _ = List.fold_left 
        (fun (acc_proof, acc_id, seen) x ->
          if List.mem x seen then (acc_proof, acc_id, seen) else
          let seen = x :: seen in
          match x with
          | False ->
             let fi = generate_id () in
             ((fi, FalsAST, [Not False], [], []) :: acc_proof,
              fi :: acc_id,
              seen)
          | x when List.mem x ys -> 
              let orni = generate_id () in
              let ind = string_of_int (findi (fun y -> y = x) ys) in
              ((orni, OrnAST, [Or ys; Not x], [], [ind]) :: acc_proof,
               orni :: acc_id,
               seen)
          | _ -> raise (Debug ("| generate_acisimp_subproof: acisimp equivalence between two ors such that one of them\
                                  contains a term that doesn't occur in the other one or isn't false |"))
        ) ([], [], []) xs in
      let res2i = generate_id () in
      part1 @ part2 @
      [(res2i, ResoAST, [conc], resi :: part2_ids, [])]
  (* Given asmp x1 v ... v xn and conc x:
    if conc is true, then prove using the true rule
    otherwise the only possibility for xi is x or false or both
    -------------asmp   ------------------------------------orp   ------false
    x1 v ... v xn       ~(x1 v ... v xn), x, ..., x, false        ~false
    --------------------------------------------------------------------res
                                    x
  *)
  | Or xs, True ->
    let ti = generate_id () in
    [(ti, TrueAST, [True], [], [])]
  | Or xs, y ->
      let uniq_xs, steps, res_ids, _ = List.fold_left
        (fun (acc_uniq_xs, acc_proof, acc_ids, seen) x ->
          if List.mem x seen then (acc_uniq_xs, acc_proof, acc_ids, seen) else
          match x with
          | x when x = y ->
              x :: acc_uniq_xs, acc_proof, acc_ids, x :: seen
          | False ->
              let fi = generate_id () in
              x :: acc_uniq_xs, (fi, FalsAST, [False], [], []) :: acc_proof, fi :: acc_ids, x :: seen
          | _ -> raise (Debug ("| generate_acisimp_subproof: acisimp equivalence between an or and a singleton\
                                  such that the or contains something other than the singleton and false |"))
        ) ([], [], [], []) xs in
      let orpi = generate_id () in
      let resi = generate_id () in
      ((orpi, OrpAST, Not (Or xs) :: uniq_xs, [], []) :: steps) @
      [(resi, ResoAST, [y], asmpi :: orpi :: res_ids, [])]
  (* Given asmp x and conc x v x1 v ... v xn:
            --asmp
            x
     --------------weaken   --------------------orn      --------------------orn
     x, x1, ..., xn         x v x1 v ... v xn, x    ...  x v x1 v ... v xn, xn
     -------------------------------------------------------------------------res
                                  x v x1 v ... v xn
    Weaken only by the unique xis in conc and also project only those by orn
  *)
  | y, Or xs ->
      let uniq_xs, steps, orn_ids, _ = List.fold_left 
        (fun (acc_uniq_xs, acc_proof, acc_ids, seen) x -> 
          if List.mem x seen then (acc_uniq_xs, acc_proof, acc_ids, seen) else
          let orni = generate_id () in
          let ind = string_of_int (findi (fun y -> y = x) xs) in
          (x :: acc_uniq_xs,
           (orni, OrnAST, [Or xs; x], [], [ind]) :: acc_proof,
           orni :: acc_ids,
           x :: seen)
        ) ([], [], [], []) xs in
      let weakeni = generate_id () in
      let resi = generate_id () in
      let weaken_cl = if List.mem y uniq_xs then uniq_xs else y :: uniq_xs in
      ((weakeni, WeakenAST, weaken_cl, [asmpi], []) :: steps) @
      [(resi, ResoAST, [Or xs], weakeni :: orn_ids, [])]
  | _ -> raise (Debug ("| generate_acisimp_subproof: equivalence type not supported |"))

let process_simplify (c : certif) : certif =
  let rec process_simplify_aux (acc : certif) (c : certif) : certif =
  match c with
  (* x_1 ^ ... ^ x_n <-> y *)
  | (i, AndsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* x_1 ^ ... F ... ^ x_n <-> F *)
       | [Eq ((And xs as lhs), (False as rhs))] when (List.exists ((=) False) xs) ->
         (* x ^ F <-> F
            LTR:
            -----asmp   -----------andp
            x ^ F       ~(x ^ F), F
            -----------------------res
                       F
         *)
         let a2bi = generate_id () in
         let ind = string_of_int (findi (term_eq False) xs) in
         let andpi = generate_id () in
         let a2b = [(andpi, AndpAST, [Not lhs; False], [], [ind]);
                    (generate_id (), ResoAST, [False], [a2bi; andpi], [])] in
         (*
            RTL:
             ---asmp             
              F
            --------weaken  ---false             
            F, x ^ F         ~F             
            ------------------res
                  x ^ F
         *)
         let b2ai = generate_id () in
         let wi = generate_id () in
         let fi = generate_id () in
         let b2a = [(wi, WeakenAST, [False; lhs], [b2ai], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [lhs], [wi; fi], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x_1 ^ ... x_i ... x_j ... ^ x_n <-> F, if x_i = ~x_j *)
       | [Eq ((And xs as lhs), (False as rhs))] when 
           (List.exists (fun x -> (List.exists (fun y -> neg_mod_dneg_symm y x) xs)) xs) ->
         (* x ^ ~x <-> F
            LTR:
                                          ------ass -------------andp
                                          x ^ ~x    ~(x ^ ~x), ~x
                                          -----------------------res  ---------imp_neg1
                                                    ~x                x -> F, x
            ------ass   ------------andp           ----------------------------res  ----------------imp_pos
            x ^ ~x      ~(x ^ ~x), x                           x -> F               ~(x -> F), ~x, F
            ------------------------res                        -------------------------------------res
                        x                                                        ~x, F
                        --------------------------------------------------------------res
                                                      F
         *)
         let a2bi = generate_id () in
         let x = List.find (fun x -> (List.exists (fun y -> y = Not x) xs)) xs in
         let x_ind = string_of_int (findi (term_eq x) xs) in
         let nx_ind = string_of_int (findi (term_eq (Not x)) xs) in
         let andpi1 = generate_id () in
         let resi1 = generate_id () in
         let impn1i = generate_id () in
         let resi2 = generate_id () in
         let imppi = generate_id () in
         let resi3 = generate_id () in
         let andpi2 = generate_id () in
         let resi4 = generate_id () in
         let a2b = [(andpi1, AndpAST, [Not lhs; Not x], [], [nx_ind]);
                    (resi1, ResoAST, [Not x], [a2bi; andpi1], []);
                    (impn1i, Impn1AST, [Imp [x; False]; x], [], []);
                    (resi2, ResoAST, [Imp [x; False]], [resi1; impn1i], []);
                    (imppi, ImppAST, [Not (Imp [x; False]); Not x; False], [], []);
                    (resi3, ResoAST, [Not x; False], [resi2; imppi], []);
                    (andpi2, AndpAST, [Not lhs; x], [], [x_ind]);
                    (resi4, ResoAST, [x], [a2bi; andpi2], []);
                    (generate_id (), ResoAST, [False], [resi3; resi4], [])] in
         (*
            RTL:
              --asmp
              F
            ---------weaken  ---false
            F, x ^ ~x         ~F
            ------------------res
                  x ^ ~x
         *)
         let b2ai = generate_id () in
         let wi = generate_id () in
         let fi = generate_id () in
         let b2a = [(wi, WeakenAST, [False; lhs], [b2ai], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [lhs], [wi; fi], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* T ^ ... ^ T <-> T *)
       | [Eq ((And xs as lhs), (True as rhs))] when (List.for_all ((=) True) xs) ->
         (* T ^ T <-> T
            LTR:
            --true
            T
          *)          
         let a2b = [(generate_id (), TrueAST, [True], [], [])] in
         (*
            RTL: (note that and_neg would prove (T ^ T, ~T, ~T) but repeats
                  are removed in SMTCoq's representation)
            ---------andn   --asmp
            T ^ T, ~T          T     
            --------------------res
                    T ^ T
         *)
         let b2ai = generate_id () in
         let andn_id = generate_id () in
         let b2a = [(andn_id, AndnAST, [lhs; Not True], [], []);
                    (generate_id (), ResoAST, [lhs], [andn_id; b2ai], [])]
                     in
         process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) b2ai lhs rhs a2b b2a) acc) tl         
       (* x_1 ^ ... ^ x_n <-> x_1 ^ ... ^ x_n', RHS has all T removed *)
       | [Eq ((And xs as lhs), (And ys as rhs))] when ((List.exists ((=) True) xs) 
            && not (List.exists ((=) True) ys)) ->
          (* x ^ y ^ T <-> x ^ y
             LTR:
             ---------asmp  ---------------andp  ---------asmp ---------------andp
             x ^ y ^ T      ~(x ^ y ^ T), x      x ^ y ^ T     ~(x ^ y ^ T), y
             ------------------------------res   -----------------------------res    -------------andn
                             x                                 y                     x ^ y, ~x, ~y
                             ---------------------------------------------------------------------res
                                                            x ^ y
          *)
          let a2bi = generate_id () in
          (* for each y in to_uniq(ys),
               find index ind of first occurrence of y in xs and return
                1. (id1', AndpAST, [Not lhs; y], [], [ind]), (id2', ResoAST, [y], [id1'; a2bi], []), 
                2. id2'
                3. ~y
                where id1' and id2' are new ids *)
          let c1, proj_ids1, projnegl1 = List.fold_left 
            (fun (s, i, n) y ->
               let ind = string_of_int (findi (term_eq y) xs) in
               let id1' = generate_id () in
               let id2' = generate_id () in
               ((id1', AndpAST, [Not lhs; y], [], [ind]) :: (id2', ResoAST, [y], [a2bi; id1'], []) :: s,
                id2' :: i,
                Not y :: n))
              ([], [], []) (to_uniq (=) ys) in
          let andni = generate_id () in
          let a2b = c1 @ 
                    [(andni, AndnAST, rhs :: projnegl1, [], []);
                     (generate_id (), ResoAST, [rhs], andni :: proj_ids1, [])] in
          (*
             RTL:
             -----asmp  -----------andp   -----asmp   -----------andp
             x ^ y      ~(x ^ y), x       x ^ y       ~(x ^ y), y    
             ----------------------res    -----------------------res ---true  ---------------------andn
                        x                             y               T       x ^ y ^ T, ~x, ~y, ~T
               ------------------------------------------------------------------------------------res
                                                      x ^ y ^ T
          *)
          let b2ai = generate_id () in
          let ti = generate_id () in
          (* for each x in to_uniq(xs) except x = T, 
              find index ind of first occurrence of x in ys and return
              1. (id1', AndpAST, [Not rhs; x], [], [ind]) :: (id2', ResoAST, [x], [b2ai; id1'], []])
              2. id2'
              3. ~x
              where id1' and id2' are new ids *)
          let c2, proj_ids2, projnegl2 = List.fold_left 
            (fun (s, i, n) x ->
              if x = True then (s, i, n)
              else
                let ind = string_of_int (findi (term_eq x) ys) in
                let id1' = generate_id () in
                let id2' = generate_id () in
                ((id1', AndpAST, [Not rhs; x], [], [ind]) :: (id2', ResoAST, [x], [b2ai; id1'], []) :: s,
                 id2' :: i,
                 Not x :: n))
            ([], [], []) (to_uniq (=) xs) in
          let andni = generate_id () in
          let b2a = c2 @
                    [(ti, TrueAST, [True], [], []);
                     (andni, AndnAST, lhs :: Not True :: projnegl2, [], []);
                     (generate_id (), ResoAST, [lhs], andni :: ti :: proj_ids2, [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x_1 ^ ... ^ x_n <-> x_1 ^ ... ^ x_n', RHS has all repeated literals removed *)
       | [Eq ((And xs as lhs), (And ys as rhs))] when (exists_dup xs) && not (exists_dup ys) ->
          (* x ^ y ^ x <-> x ^ y
             LTR:
             ---------asmp ----------------andp ---------asmp  ----------------andp
             x ^ y ^ x     ~(x ^ y ^ x), x      x ^ y ^ x      ~(x ^ y ^ x), y    
             ------------------------------res  -------------------------------res    -------------andn
                           x                                   y                      x ^ y, ~x, ~y
                           ------------------------------------------------------------------------res
                                                            x ^ y
          *)
          let a2bi = generate_id () in
          (* for each y in to_uniq(ys),
               find index ind of first occurrence of y in xs and return
                1. (id1', AndpAST, [Not lhs; y], [], [ind]) :: (id2', ResoAST, [y], [a2bi; id1'], [])
                2. id2'
                3. ~y 
                where id1' and id2' are new ids *)
          let c1, proj_ids1, projnegl1 = List.fold_left
            (fun (s, i, n) y -> 
              let ind = string_of_int (findi (term_eq y) xs) in
              let id1' = generate_id () in
              let id2' = generate_id () in
              ((id1', AndpAST, [Not lhs; y], [], [ind]) :: (id2', ResoAST, [y], [a2bi; id1'], []) :: s,
               id2' :: i,
               Not y :: n))
              ([], [], []) (to_uniq (=) ys) in
          let andni = generate_id () in
          let a2b = c1 @
                    [(andni, AndnAST, rhs :: projnegl1, [], []);
                     (generate_id (), ResoAST, [rhs], andni :: proj_ids1, [])] in
          (*
             RTL: Note that andn would project the repeated literals (another ~x here), but 
                  SMTCoq's representation would remove repeats
             -----asmp  -------------andp -----asmp   -------------andp
             x ^ y       ~(x ^ y), x      x ^ y        ~(x ^ y), y    
             ------------------------res  -------------------------res  -----------------andn
                        x                             y                 x ^ y ^ x, ~x, ~y
                        -----------------------------------------------------------------res
                                                      x ^ y ^ x
          *)
          let b2ai = generate_id () in
          (* for each y in to_uniq(ys)
               find index ind of first occurrence of y in ys and return
                1. (id1', AndpAST, [Not rhs; y], [], [ind]) :: (id2', ResoAST, [y], [b2ai; id1'], [])
                2. id2'
                3. ~x 
                where id1' and id2' are new ids *)
          let c2, proj_ids2, projnegl2 = List.fold_left 
            (fun (s, i, n) y ->
              let ind = string_of_int (findi (term_eq y) ys) in
              let id1' = generate_id () in
              let id2' = generate_id () in
                ((id1', AndpAST, [Not rhs; y], [], [ind]) :: (id2', ResoAST, [y], [b2ai; id1'], []) :: s,
                 id2' :: i,
                 Not y :: n))
            ([], [], []) (to_uniq (=) ys) in
          let andni = generate_id () in
          let b2a = c2 @
                    [(andni, AndnAST, lhs :: projnegl2, [], []);
                     (generate_id (), ResoAST, [lhs], andni :: proj_ids2, [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x_1 ^ ... ^ x_n <-> x_i, RHS has all repeated literals removed (singleton `and` case) *)
       | [Eq ((And xs as lhs), x)] ->
         (* x ^ ... ^ x <-> x
            LTR:
            -----------asmp ----------------andp
            x ^ ... ^ x     ~(x ^ ... ^ x), x   
            ------------------------------res
                          x
         *)
         let a2bi = generate_id () in
         let andpi = generate_id () in
         let a2b = [(andpi, AndpAST, [Not lhs; x], [], ["0"]);
                    (generate_id (), ResoAST, [x], [a2bi; andpi], [])] in
         (*
            RTL: Note that andn would project the repeated literals (another ~x here), but 
                 SMTCoq's representation would remove repeats
            ---asmp  ---------------andn
             x       x ^ ... ^ x, ~x    
            ------------------------res 
                  x ^ ... ^ x
         *)
         let b2ai = generate_id () in
         let andni = generate_id () in
         let b2a = [(andni, AndnAST, [lhs; Not x], [], []);
                    (generate_id (), ResoAST, [lhs], [b2ai; andni], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs x a2b b2a) acc) tl
       | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for and_simplify at id "^i^" |"))
       | _ -> raise (Debug ("| process_simplify: expecting and_simplify to derive a singleton equivalence at id "^i^" |")))
  (* x_1 v ... v x_n <-> y *)
  | (i, OrsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* x_1 v ... T ... x_n <-> T *)
       | [Eq ((Or xs as lhs), (True as rhs))] when (List.exists ((=) True) xs) ->
         (* x v T <-> T
            LTR:
            --true
            T
         *)
         let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
         let orn_id = generate_id () in
         (*
            RTL:
            --asmp   -----------orn
            T        (x v T), ~T
            --------------------res
                   x v T
         *)
         let b2ai = generate_id () in
         let orn_a = string_of_int (findi (term_eq True) xs) in
         let b2a = [(orn_id, OrnAST, [lhs; Not True], [], [orn_a]);
                    (generate_id (), ResoAST, [lhs], [b2ai; orn_id], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) b2ai lhs rhs a2b b2a) acc) tl
      (* x_1 v ... x_i ... x_j ... x_n <-> T, if x_i = ~x_j *)
      | [Eq ((Or xs as lhs), (True as rhs))] when 
         (List.exists (fun x -> (List.exists (fun y -> neg_mod_dneg_symm y x) xs)) xs) ->
         (* x v ~x <-> T
            LTR:
            --true
             T
         *)
         let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
         (*
            RTL:
            --------------orn    -------------orn
            (x v ~x), ~x         (x v ~x), ~~x
            ----------------------------------res
                          x v ~x
         *)
         let orn_id1 = generate_id () in
         let orn_id2 = generate_id () in
         let x = List.find (fun x -> (List.exists (fun y -> y = Not x) xs)) xs in
         let x_id = string_of_int (findi (term_eq x) xs) in
         let nx_id = string_of_int (findi (term_eq (Not x)) xs) in
         let b2a = [(orn_id1, OrnAST, [lhs; Not x], [], [x_id]);
                    (orn_id2, OrnAST, [lhs; x], [], [nx_id]);
                    (generate_id (), ResoAST, [lhs], [orn_id1; orn_id2], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl      
       (* F v ... v F <-> F *)
       | [Eq ((Or xs as lhs), (False as rhs))] when (List.for_all ((=) False) xs) ->
          (* F v F <-> F
             LTR: (Note that or_pos would derive another F but SMTCoq would only store one F)
             -----asmp  -----------orp
             F v F      ~(F v F), F
             ----------------------res
                        F
          *)
           let a2bi = generate_id () in
           let orp_id = generate_id () in
           let a2b = [(orp_id, OrpAST, [Not lhs; False], [],[]);
                      (generate_id (), ResoAST, [rhs], [orp_id; a2bi], [])] in
          (*
             RTL:
             --asmp   ---------orn
             F        F v F, ~F
             ------------------res
                    F v F
          *)
           let b2ai = generate_id () in
           let orn_id = generate_id () in
           let b2a = [(orn_id, OrnAST, (lhs :: [Not rhs]), [], [string_of_int 0]);
                      (generate_id (), ResoAST, [lhs], [orn_id; b2ai], [])] in
           process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x_1 v ... v x_n <-> x_1 v ... x_n', RHS has all F removed *)
       | [Eq ((Or xs as lhs), (Or ys as rhs))] when ((List.exists ((=) False) xs) 
            && not (List.exists ((=) False) ys)) ->
          (* x v y v F <-> x v y
             LTR:
             ---------asmp  ---------------------orp  --false
             x v y v F      ~(x v y v F), x, y, F     ~F
             --------------------------------------------res  ---------orn   ---------orn
                                 x, y                          x v y, ~x      x v y, ~y
                                 ------------------------------------------------------res
                                                         x v y
          *)
           let a2bi = generate_id () in
           let orpi = generate_id () in
           let resi = generate_id () in
           let fi = generate_id () in
           (* for each y in to_uniq(ys), return
              find index ind of first occurrence of y in ys and return
              1. fresh id i'
              2. (i', OrnAST, [rhs; Not y], [], [ind]) *)
           let ornis, orns = List.fold_left
            (fun (i, r) y ->
               let i' = generate_id () in
               let ind = string_of_int (findi (term_eq y) ys) in
               i' :: i,
               (i', OrnAST, [rhs; Not y], [], [ind]) :: r)
            ([], []) (to_uniq (=) ys) in
            (* xs' = xs - False *)
            let xs' = remove False xs in
            let a2b = [(orpi, OrpAST, Not lhs :: xs, [], []);
                       (fi, FalsAST, [Not False], [], []);
                       (resi, ResoAST, xs', [a2bi; orpi; fi], [])] @ 
                      orns @
                      [(generate_id (), ResoAST, [rhs], resi :: ornis, [])] in
          (*
            RTL:
            -----asmp   --------------orp
            x v y       ~(x v y), x, y
            --------------------------res   ---------------orn   ---------------orn
                        x,y                 (x v y v F), ~x      (x v y v F), ~y
                        --------------------------------------------------------res
                                                   x v y v F
          *)
           let b2ai = generate_id () in
           let orpi = generate_id () in
           let resi = generate_id () in
           (* for each y in to_uniq(ys),
                find index ind of first occurrence of y in xs and return
                 1. (id', OrnAST, [lhs; ~y], [], [ind]), where id' is a new id
                 2. id' *)
           let c, proj_ids = List.fold_left 
             (fun (s, i) y -> 
               let ind = string_of_int (findi (term_eq y) xs) in
               let id' = generate_id () in
               ((id', OrnAST, [lhs; Not y], [], [ind]) :: s,
                id' :: i))
             ([], []) (to_uniq (=) ys) in
           let b2a = [(orpi, OrpAST, Not rhs :: (to_uniq (=) ys), [], []);
                      (resi, ResoAST, ys, [b2ai; orpi], [])] @
                     c @
                     [(generate_id (), ResoAST, [lhs], resi :: proj_ids, [])] in
           process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x_1 v ... v x_n <-> x_1 v ... x_n', RHS has all repeated literals removed *)
       | [Eq ((Or xs as lhs), (Or ys as rhs))] when (exists_dup xs) && not (exists_dup ys) ->
          (* x v y v x <-> x v y
             LTR: Duplicates are removed in orp by SMTCoq's representation
             ---------asmp ------------------orp
             x v y v x     ~(x v y v x), x, y
             --------------------------------res   ---------orn   ---------orn
                            x, y                   x v y, ~x      x v y, ~y
                            -----------------------------------------------res
                                                x v y
          *)
           let a2bi = generate_id () in
           let orpi = generate_id () in
           let resi = generate_id () in
           (* for each y in to_uniq(ys),
                find index ind of first occurrence of y in ys and return
                 1. (id', OrnAST, [rhs; ~y], [], [ind]), where id' is a new id
                 2. id' *)
                 let c, proj_ids = List.fold_left 
                 (fun (s, i) y -> 
                   let ind = string_of_int (findi (term_eq y) xs) in
                   let id' = generate_id () in
                   ((id', OrnAST, [rhs; Not y], [], [ind]) :: s,
                    id' :: i))
                 ([], []) (to_uniq (=) ys) in
           let a2b = [(orpi, OrpAST, Not lhs :: ys, [], []);
                      (resi, ResoAST, ys, [a2bi; orpi], [])] @
                     c @
                     [(generate_id (), ResoAST, [lhs], resi :: proj_ids, [])] in
          (*
             RTL:
             -----asmp  --------------orp
             x v y      ~(x v y), x, y
             -------------------------res ---------------orn   ---------------orn
                        x,y               (x v y v x), ~x      (x v y v x), ~y
                        ------------------------------------------------------res
                                             x v y v x
          *)           
           let b2ai = generate_id () in
           let orpi = generate_id () in
           let resi = generate_id () in
           (* for each y in ys,
               find index ind of first occurrence of y in xs and return
                1. (id', OrnAST, [lhs; Not y], [], [ind]), where id' is a new id
                2. id' *)
           let c, proj_ids = List.fold_left 
            (fun (s,i) y -> 
              let ind = string_of_int (findi (term_eq y) xs) in
              let id' = generate_id () in
              ((id', OrnAST, [lhs; Not y], [], [ind]) :: s,
               id' :: i))
              ([], []) ys in
           let b2a = [(orpi, OrpAST, Not rhs :: ys, [], []);
                      (resi, ResoAST, ys, [b2ai; orpi], [])] @ 
                     c @
                     [(generate_id (), ResoAST, [lhs], resi :: proj_ids, [])] in 
           process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for or_simplify at id "^i^" |"))
       | _ -> raise (Debug ("| process_simplify: expecting or_simplify to derive a singleton equivalence at id "^i^" |")))
  (* ~x <-> y *)
  | (i, NotsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* ~F <-> T *)
          | [Eq ((Not False as lhs), (True as rhs))] ->
          (*
             LTR:
             --true
             T
          *)
          let a2b = [(generate_id (), TrueAST, [True], [], [])] in
          (*
             RTL:
             --false
             ~F
          *)          
          let b2a = [(generate_id (), FalsAST, [Not False], [], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
       (* ~T <-> F *)
       | [Eq ((Not True as lhs), (False as rhs))] ->
          (*
             LTR:
             --asmp ---------imp_neg1
             ~T     T -> F, T
             ----------------res
                  T -> F
                  -----imp  --true
                  ~T, F      T    
                  ------------res
                        F
          *)
          let a2bi = generate_id () in
          let impn_id = generate_id () in
          let res_id = generate_id () in
          let imp_id = generate_id () in
          let t_id = generate_id () in
          let a2b = [(impn_id, Impn1AST, [Imp [True; False]; True], [], []);
                     (res_id, ResoAST, [Imp [True; False]], [a2bi;impn_id], []);
                     (imp_id, ImpAST, [Not True; False], [res_id], []);
                     (t_id, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [False], [imp_id; t_id], [])] in
          (*
             RTL:
               ---asmp
                F
             --------weaken   ------false
             F, ~T             ~F
             ------------------------res
                         ~T
          *)
          let b2ai = generate_id () in
          let weaki = generate_id () in
          let fi = generate_id () in
          let b2a = [(weaki, WeakenAST, [False; Not True], [b2ai], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [Not True], [weaki; fi], [])] in         
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ~~x <-> x *)
       | [Eq (Not (Not x), y)] when x = y -> 
         (* Replace this by the derivation:
            -----------------eqn1   ------------------eqn2
            ~~x = x, ~~~x, ~x         ~~x = x, ~~x, x
            ------------------------------------------res
                             ~~x = x *)
          let eqn1i = generate_id () in
          let eqn2i = generate_id () in
          process_simplify_aux (List.rev_append
            [(eqn1i, Equn1AST, [Eq ((Not (Not x)), x); Not x], [], []);
             (eqn2i, Equn2AST, [Eq ((Not (Not x)), x); x], [], []);
             (i, ResoAST, [Eq ((Not (Not x)), x)], [eqn1i; eqn2i], [])] acc) tl
       (* | [Eq _] -> process_simplify_aux (((i, NotsimpAST, cl, p, a)) :: acc) tl *)
       | _ -> raise (Debug ("| process_simplify: expecting not_simplify to derive a singleton equivalence at id "^i^" |")))
  (* (x -> y) <-> z *)
  | (i, ImpsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* (~x -> ~y) <-> (y -> x) *)
       | [Eq ((Imp [Not x; Not y] as lhs), (Imp [b; a] as rhs))] when (x = a && y = b) ->
          (*
             LTR:
             --------asmp   --------------------impp
             ~x -> ~y       ~(~x -> ~y), ~~x, ~y
             -----------------------------------res   ---------impn1   -----------impn2
                           ~~x, ~y                    y -> x, y        y -> x, ~x
                           ------------------------------------------------------res
                                                   y -> x
          *)
          let a2bi = generate_id () in
          let imppi1 = generate_id () in
          let resi1 = generate_id () in
          let impn1i1 = generate_id () in
          let impn2i1 = generate_id () in
          let a2b = [(imppi1, ImppAST, [Not lhs; x; Not y], [], []);
                     (resi1, ResoAST, [x; Not y], [a2bi; imppi1], []);
                     (impn1i1, Impn1AST, [rhs; y], [], []);
                     (impn2i1, Impn2AST, [rhs; Not x], [], []);
                     (generate_id (), ResoAST, [rhs], [resi1; impn1i1; impn2i1], [])] in
          (*
             RTL:
             ------asmp ----------------impp
             y -> x     ~(y -> x), ~y, x
             ---------------------------res     ------------impn1  -------------impn2
                        ~y, x                   ~x -> ~y, ~x       ~x -> ~y, ~~y
                        --------------------------------------------------------res
                                                ~x -> ~y
          *)
          let b2ai = generate_id () in
          let imppi2 = generate_id () in
          let resi2 = generate_id () in
          let impn1i2 = generate_id () in
          let impn2i2 = generate_id () in
          let b2a = [(imppi2, ImppAST, [Not rhs; Not y; x], [], []);
                     (resi2, ResoAST, [Not y; x], [b2ai; imppi2], []);
                     (impn1i2, Impn1AST, [lhs; Not x], [], []);
                     (impn2i2, Impn2AST, [lhs; y], [], []);
                     (generate_id (), ResoAST, [lhs], [resi2; impn1i2; impn2i2], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (F -> x) <-> T *)
       | [Eq ((Imp [False; x] as lhs), (True as rhs))] ->
          (*
             LTR:
             --true
             T
          *)
          let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
          (*
             RTL:
             ---------impn1  --false
             F -> x, F        ~F
             ---------------------res
                     F -> x
          *)
          let impni = generate_id () in
          let fi = generate_id () in
          let b2a = [(impni, Impn1AST, [Imp [False; x]; False], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [Imp [False; x]], [impni; fi], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
       (* (x -> T) <-> T *)
       | [Eq ((Imp [x; True] as lhs), (True as rhs))] ->
          (*
             LTR:
             --true
             T
          *)
          let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
          (*
             RTL:
             --asmp   ----------impn2
             T        x -> T, ~T
             -------------------res
                   x -> T
          *)
          let b2ai = generate_id () in
          let impni = generate_id () in
          let b2a = [(impni, Impn2AST, [lhs; Not True], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai;impni], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) b2ai lhs rhs a2b b2a) acc) tl
       (* (T -> x) <-> x *)
       | [Eq ((Imp [True; x] as lhs), (a as rhs))] when (x = a) ->
          (*
             LTR:
             ------asmp -----------------impp
             T -> x     ~(T -> x), ~T, x
             ---------------------------res   --true
                        ~T, x                  T
                        ------------------------res
                                    x
          *)
          let a2bi = generate_id () in
          let imppi = generate_id () in
          let resi = generate_id () in
          let ti = generate_id () in
          let a2b = [(imppi, ImppAST, [Not lhs; Not True; x], [], []);
                     (resi, ResoAST, [Not True; x], [a2bi; imppi], []);
                     (ti, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [rhs], [resi; ti], [])] in
          (*
             RTL:
             --asmp   -----------impn2
             x        T -> x, ~x
             -------------------res
                    T -> x
          *)
          let b2ai = generate_id () in
          let impn2i = generate_id () in
          let b2a = [(impn2i, Impn2AST, [lhs; Not x], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai; impn2i], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x -> F) <-> ~x *)
       | [Eq ((Imp [x;False] as lhs), (Not a as rhs))] when (x = a) ->
          (*
             LTR:
             ------asmp ----------------impp
             x -> F     ~(x -> F), ~x, F
             ---------------------------res  --false
                        ~x, F                ~F
                        -----------------------res
                                   ~x
          *)
          let a2bi = generate_id () in
          let imppi = generate_id () in
          let resi = generate_id () in
          let fi = generate_id () in
          let a2b = [(imppi, ImppAST, [Not lhs; Not x; False], [], []);
                     (resi, ResoAST, [Not x; False], [a2bi; imppi], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [rhs], [resi; fi], [])] in
          (*
             RTL:
             --asmp   ---------impn1
             ~x       x -> F, x
             ------------------res
                  x -> F
          *)
          let b2ai = generate_id () in
          let impn_id = generate_id () in
          let b2a = [(impn_id, Impn1AST, [lhs; x], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai;impn_id], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x -> x) <-> T *)
       | [Eq ((Imp [x;a] as lhs), (True as rhs))] when (x = a) ->
          (*
             LTR:
             --true
             T
          *)
          let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
          (*
             RTL:
             ---------impn1  ----------impn2
             x -> x, x       x -> x, ~x
             --------------------------res
                         x -> x
          *)
          let impn1i = generate_id () in
          let impn2i = generate_id () in
          let b2a = [(impn1i, Impn1AST, [Imp [x;x]; x], [], []);
                     (impn2i, Impn2AST, [Imp [x;x]; Not x], [], []);
                     (generate_id (), ResoAST, [lhs], [impn1i;impn2i], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
       (* (~x -> x) <-> x *)
       | [Eq ((Imp [Not x;a] as lhs), (b as rhs))] when (x = a && x = b) ->
          (*
             LTR: (SMTCoq will remove double negations and duplicates)
             -------asmp  ------------------impp
             ~x -> x      ~(~x -> x), ~~x, x
             -------------------------------res
                            x
          *)
          let a2bi = generate_id () in
          let imppi = generate_id () in
          let a2b = [(imppi, ImppAST, [Not lhs; x; x], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi;imppi],[])] in
          (*
             RTL:
             --asmp -----------impn1
             x      ~x -> x, ~x
             ------------------res
                  ~x -> x
          *)
          let b2ai = generate_id () in
          let impni = generate_id () in
          let b2a = [(impni, Impn1AST, [lhs; Not x], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai;impni], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x -> ~x) <-> ~x *)
       | [Eq ((Imp [x; Not a] as lhs), (Not b as rhs))] when (x = a && x = b) ->
          (*
             LTR: (SMTCoq will remove duplicates)
             -------asmp  ------------------impp
             x -> ~x      ~(x -> ~x), ~x, ~x
             -------------------------------res
                           ~x
          *)
          let a2bi = generate_id () in
          let imppi = generate_id () in
          let a2b = [(imppi, ImppAST, [Not lhs; Not x; Not x], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi; imppi], [])] in
          (*
             RTL:
             --asmp   ----------impn1
             ~x       x -> ~x, x
             -------------------res
                  x -> ~x
          *)
          let b2ai = generate_id () in
          let impn1i = generate_id () in
          let b2a = [(impn1i, Impn1AST, [lhs; x], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai; impn1i], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for implies_simplify at id "^i^" |"))
       | _ -> raise (Debug ("| process_simplify: expecting implies_simplify to derive a singleton equivalence at id "^i^" |")))
  (* (x <-> y) <-> z *)
  | (i, EqsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* (~x <-> ~y) <-> (x <-> y) *)
       | [Eq ((Eq (Not x, Not y) as lhs),(Eq (a, b) as rhs))] when x = a && y = b ->
          (*
             LTR:
             -----------------eqn1  	----------------------eqp1	-----------------eqn2	----------------------eqp2
             (x <-> y), ~x, ~y		   ~(~x <-> ~y), ~x, ~~y		    (x <-> y), x, y			  ~(~x <-> ~y), ~~x, ~y
             ---------------------------------------------res	    -------------------------------------------res	-----------asmp
             		    (x <-> y), ~x, ~(~x <-> ~y)							              (x <-> y), x, ~(~x <-> ~y)					     (~x <-> ~y)
             		    --------------------------------------------------------------------------------------------------------res
             														                        (x <-> y)
          *)
          let a2bi = generate_id () in
          let eqn1i = generate_id () in
          let eqp1i = generate_id () in
          let resi1 = generate_id () in
          let eqn2i = generate_id () in
          let eqp2i = generate_id () in
          let resi2 = generate_id () in
          let a2b = [(eqn1i, Equn1AST, [rhs; Not x; Not y], [], []);
                     (eqp1i, Equp1AST, [Not lhs; Not x; y], [], []);
                     (resi1, ResoAST, [lhs; Not x; rhs], [eqn1i; eqp1i], []);
                     (eqn2i, Equn2AST, [rhs; x; y], [], []);
                     (eqp2i, Equp2AST, [Not lhs; x; Not y], [], []);
                     (resi2, ResoAST, [lhs; x; rhs], [eqn2i; eqp2i], []);
                     (generate_id (), ResoAST, [rhs], [resi1; resi2; a2bi], [])] in
          (*
             RTL:
             ---------------------eqn1	-----------------eqp1	--------------------eqn2	-----------------eqp2
             (~x <-> ~y), ~~x, ~~y		~(x <-> y), x, ~y		   (~x <-> ~y), ~x, ~y			~(x <-> y), ~x, y
             ---------------------------------------------res	---------------------------------------------res	---------asmp
             		        (~x <-> ~y), x, ~(x <-> y)							        (~x <-> ~y), ~x, ~(x <-> y)					     (x <-> y)
             		        --------------------------------------------------------------------------------------------------res
             														                          (~x <-> ~y)
          *)
          let b2ai = generate_id () in
          let eqn1i = generate_id () in
          let eqp1i = generate_id () in
          let resi1 = generate_id () in
          let eqn2i = generate_id () in
          let eqp2i = generate_id () in
          let resi2 = generate_id () in
          let b2a = [(eqn1i, Equn1AST, [lhs; x; y], [], []);
                     (eqp1i, Equp1AST, [Not rhs; x; Not y], [], []);
                     (resi1, ResoAST, [lhs; x; rhs], [eqn1i; eqp1i], []);
                     (eqn2i, Equn2AST, [lhs; Not x; Not y], [], []);
                     (eqp2i, Equp2AST, [Not rhs; Not x; y], [], []);
                     (resi2, ResoAST, [lhs; Not x; rhs], [eqn2i; eqp2i], []);
                     (generate_id (), ResoAST, [lhs], [resi1; resi2; b2ai], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x <-> x) <-> T *)
       | [Eq ((Eq (x, a) as lhs), (True as rhs))]  when x = a ->
          (*
             LTR:
             ---true
              T
          *)
          let a2b = [(generate_id (), TrueAST, [True], [], [])] in
          (*
             RTL:
             ---------------eqn1  -------------eqn2
             x <-> x, ~x, ~x      x <-> x, x, x
             ----------------------------------res
                            x <-> x
          *)
          let eqn1i = generate_id () in
          let eqn2i = generate_id () in
          let b2a = [(eqn1i, Equn1AST, [lhs; Not x; Not x], [], []);
                     (eqn2i, Equn2AST, [lhs; x; x], [], []);
                     (generate_id (), ResoAST, [lhs], [eqn1i; eqn2i], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
       (* (x <-> ~x) <-> F *)
       | [Eq ((Eq (x, Not a) as lhs), (False as rhs))] when x = a ->
          (*
             LTR:
             -------------------eqp2  ---------impn1  ----------------impp   -------------------eqp1    --------asmp
             ~(x <-> ~x), ~x, ~x      x -> F, x       ~(x -> F), ~x, F       ~(x <-> ~x), x, ~~x        x <-> ~x
             ---------------------------------------------------------------------------------------------------res
                                                                F
          *)
          let a2bi = generate_id () in
          let eqp2i = generate_id () in
          let impn1i = generate_id () in
          let imppi = generate_id () in
          let eqp1i = generate_id () in
          let a2b = [(eqp2i, Equp2AST, [Not lhs; Not x; Not x], [], []);
                     (impn1i, Impn1AST, [Imp [x; False]; x], [], []);
                     (imppi, ImppAST, [Not (Imp [x; False]); Not x; False], [], []);
                     (eqp1i, Equp1AST, [Not lhs; x; x], [], []);
                     (generate_id (), ResoAST, [rhs], [eqp2i; impn1i; imppi; eqp1i; a2bi], [])] in
          (*
             RTL: 
                ---asmp               
                 F
            -----------weaken  ---false
            F, x <-> ~x           ~F
            ------------------------res
                    x <-> ~x
          *)
          let b2ai = generate_id () in
          let wi = generate_id () in
          let fi = generate_id () in
          let b2a = [(wi, WeakenAST, [False; lhs], [b2ai], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [lhs], [wi; fi], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (~x <-> x) <-> F *)
       | [Eq ((Eq (Not x, a) as lhs), (False as rhs))] when x = a ->
          (*
             LTR:
             -------------------eqp1  ---------impn1  ----------------impp ---------------------eqp2  --------asmp
             ~(~x <-> x), ~x, ~x      x -> F, x       ~(x -> F), ~x, F     ~(~x <-> x), ~~x, x        x <-> ~x
             --------------------------------------------------------------------------------------------------
                                                            F
          *)
          let a2bi = generate_id () in
          let eqp1i = generate_id () in
          let impn1i = generate_id () in
          let imppi = generate_id () in
          let eqp2i = generate_id () in
          let a2b = [(eqp1i, Equp1AST, [Not lhs; Not x; Not x], [], []);
                     (impn1i, Impn1AST, [Imp [x; False]; x], [], []);
                     (imppi, ImppAST, [Not (Imp [x; False]); Not x; False], [], []);
                     (eqp2i, Equp2AST, [Not lhs; x; x], [], []);
                     (generate_id (), ResoAST, [rhs], [eqp1i; impn1i; imppi; eqp2i; a2bi], [])] in
          (*
             RTL:
                ---asmp               
                 F
            -----------weaken  ---false
            F, ~x <-> x           ~F
            ------------------------res
                    ~x <-> x
          *)                     
          let b2ai = generate_id () in
          let wi = generate_id () in
          let fi = generate_id () in
          let b2a = [(wi, WeakenAST, [False; lhs], [b2ai], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [lhs], [wi; fi], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (T <-> x) <-> x *)
       | [Eq ((Eq (True, x) as lhs), (a as rhs))] when x = a ->
          (*
             LTR:
             -------asmp  -----------------eqp2 ---true
             T <-> x      ~(T <-> x), ~T, x      T
             -------------------------------------res
                               x
          *)
          let a2bi = generate_id () in
          let eqp2i = generate_id () in
          let ti = generate_id () in
          let a2b = [(eqp2i, Equp2AST, [Not lhs; Not True; x], [], []);
                     (ti, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi; eqp2i; ti], [])] in
          (*
             RTL:
             --asmp  -----------------eqn1 ---true
             x       (T <-> x), ~T, ~x      T
             --------------------------------res
                          T <-> x
          *)
          let b2ai = generate_id () in
          let eqn1i = generate_id () in
          let ti = generate_id () in
          let b2a = [(eqn1i, Equn1AST, [lhs; Not True; Not x], [], []);
                     (ti, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai; eqn1i; ti], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x <-> T) <-> x *)
       | [Eq ((Eq (x, True) as lhs), (a as rhs))] when x = a ->
          (*
             LTR:
             -------asmp  -----------------eqp1 ---true
             x <-> T      ~(x <-> T), x, ~T      T
             -------------------------------------res
                               x
          *)
          let a2bi = generate_id () in
          let eqp1i = generate_id () in
          let ti = generate_id () in
          let a2b = [(eqp1i, Equp1AST, [Not lhs; x; Not True], [], []);
                     (ti, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi; eqp1i; ti], [])] in
          (*
             RTL:
             --asmp  -----------------eqn1 ---true
             x       (x <-> T), ~x, ~T      T
             --------------------------------res
                          x <-> T
          *)
          let b2ai = generate_id () in
          let eqn1i = generate_id () in
          let ti = generate_id () in
          let b2a = [(eqn1i, Equn1AST, [lhs; Not x; Not True], [], []);
                     (ti, TrueAST, [True], [], []);
                     (generate_id (), ResoAST, [rhs], [b2ai; eqn1i; ti], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (F <-> x) <-> ~x *)
       | [Eq ((Eq (False, x) as lhs), (Not a as rhs))] when x = a ->
          (*
             LTR:
             -------asmp  -----------------eqp1 ---false
             F <-> x      ~(F <-> x), F, ~x      ~F
             -------------------------------------res
                               ~x
          *)
          let a2bi = generate_id () in
          let eqpi1 = generate_id () in
          let fi = generate_id () in
          let a2b = [(eqpi1, Equp1AST, [Not lhs; Not x], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi; eqpi1; fi], [])] in
          (*
             RTL:
             --asmp  -----------------eqn2 ---false
             ~x      (F <-> x), F, x        ~F
             --------------------------------res
                          F <-> x
          *)
          let b2ai = generate_id () in
          let eqn2i = generate_id () in
          let fi = generate_id () in
          let b2a = [(eqn2i, Equn2AST, [lhs; False; x], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai; eqn2i; fi], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x <-> F) <-> ~x *)
       | [Eq ((Eq (x, False) as lhs), (Not a as rhs))] when x = a ->
          (*
             LTR:
             -------asmp  -----------------eqp2 ---false
             x <-> F      ~(x <-> F), ~x, F      ~F
             -------------------------------------res
                               ~x
          *)
          let a2bi = generate_id () in
          let eqp2i = generate_id () in
          let fi = generate_id () in
          let a2b = [(eqp2i, Equp2AST, [Not lhs; Not x; False], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [rhs], [a2bi; eqp2i; fi], [])] in
          (*
             RTL:
             --asmp  -----------------eqn2 ---false
             ~x      (x <-> F), x, F        ~F
             --------------------------------res
                          x <-> F
          *)
          let b2ai = generate_id () in
          let eqn2i = generate_id () in
          let fi = generate_id () in
          let b2a = [(eqn2i, Equn2AST, [lhs; x; False], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (generate_id (), ResoAST, [lhs], [b2ai; eqn2i; fi], [])] in
          process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for equiv_simplify at id "^i^" |"))
       | _ -> raise (Debug ("| process_simplify: expecting equiv_simplify to derive a singleton equivalence at id "^i^" |")))
  (* ite c x y <-> z *)
  | (i, ItesimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* ite T x y <-> x *)
       | [Eq ((Ite [True; x; y] as lhs), (a as rhs))] when x = a ->
         (*
             LTR:
             --------------------itep2  ---------asmp  --T
             ~(ite T x y), ~T, x        ite T x y      T
             -------------------------------------------res
                                  x
         *)
         let a2bi = generate_id () in
         let itep2i = generate_id () in
         let ti = generate_id () in
         let a2b = [(itep2i, Itep2AST, [Not lhs; Not True; x], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [rhs], [itep2i; a2bi; ti], [])] in
         (*
             RTL:
             -----------------iten2  --T  --asmp
             ite T x y, ~T, ~x       T    x
             ------------------------------res
                       ite T x y
         *)
         let b2ai = generate_id () in
         let iten2i = generate_id () in
         let ti = generate_id () in
         let b2a = [(iten2i, Iten2AST, [lhs; Not True; Not x], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [lhs], [iten2i; ti; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite F x y <-> y *)
       | [Eq ((Ite [False; x; y] as lhs), (b as rhs))] when y = b ->
         (*
             LTR:
             --------------------itep1  ---------asmp  --F
             ~(ite F x y), F, y         ite F x y      ~F 
             --------------------------------------------res
                                 y
         *)
         let a2bi = generate_id () in
         let itep1i = generate_id () in
         let fi = generate_id () in
         let a2b = [(itep1i, Itep1AST, [Not lhs; y], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [rhs], [itep1i; a2bi; fi], [])] in
         (*
             RTL:
             -----------------iten1  --F  --asmp
             ite F x y, F, ~y        ~F   y
             ------------------------------res
                       ite F x y
         *)
         let b2ai = generate_id () in
         let iten1i = generate_id () in
         let fi = generate_id () in
         let b2a = [(iten1i, Iten1AST, [lhs; False; Not y], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [lhs], [iten1i; fi; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c x x <-> x *)
       | [Eq ((Ite [c; x; a] as lhs), (m as rhs))] when x = a && x = m ->
         (*
             LTR:
             ------------------itep1  -------------------itep2  ---------asmp
             ~(ite c x x), c, x       ~(ite c x x), ~c, x       ite c x x
             ------------------------------------------------------------
                                          x
         *)
         let a2bi = generate_id () in
         let itep1i = generate_id () in
         let itep2i = generate_id () in
         let a2b = [(itep1i, Itep1AST, [Not lhs; c; x], [], []);
                    (itep2i, Itep2AST, [Not lhs; Not x; x], [], []);
                    (generate_id (), ResoAST, [rhs], [itep1i; itep2i; a2bi], [])] in
         (*                                 
             RTL:
             ----------------iten1  -----------------iten2  --asmp
             ite c x x, c, ~x       ite c x x, ~c, ~x        x
             -------------------------------------------------
                                 ite c x x
         *)
         let b2ai = generate_id () in
         let iten1i = generate_id () in
         let iten2i = generate_id () in
         let b2a = [(iten1i, Iten1AST, [lhs; c; Not x], [], []);
                     (iten2i, Iten2AST, [lhs; Not x; Not x], [], []);
                     (generate_id (), ResoAST, [lhs], [iten1i; iten2i; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite ~c x y <-> ite c y x *)
       | [Eq ((Ite [Not c; x; y] as lhs), (Ite [c'; b; a] as rhs))] when c = c' && x = a && y = b ->
         (*
             LTR:
             ------------------iten1  ---------------------itep2  --------------------itep1  -----------------iten2
              ite c y x, c, ~x        ~(ite ~c x y), ~~c, x       ~(ite ~c x y), ~c, y       ite c y x, ~c, ~y   
              ---------------------------------------------res    ---------------------------------------------res  ----------asmp
                      ite c y x, c, ~(ite ~c x y)                         ~(ite ~c x y), ~c, ite c y x              ite ~c x y
                      --------------------------------------------------------------------------------------------------------res   
                                                                     ite c y x
         *)
         let a2bi = generate_id () in
         let iten1i = generate_id () in
         let itep2i = generate_id () in
         let resi1 = generate_id () in
         let itep1i = generate_id () in
         let iten2i = generate_id () in
         let resi2 = generate_id () in
         let a2b = [(iten1i, Iten1AST, [rhs; Not x], [], []);
                    (itep2i, Itep2AST, [Not lhs; c; x], [], []);
                    (resi1, ResoAST, [rhs; c; Not lhs], [iten1i; itep2i], []);
                    (itep1i, Itep1AST, [Not lhs; Not c; y], [], []);
                    (iten2i, Iten2AST, [rhs; Not x; Not y], [], []);
                    (resi2, ResoAST, [Not lhs; Not c; rhs], [itep1i; iten2i], []);
                    (generate_id (), ResoAST, [rhs], [resi1; resi2; a2bi], [])] in
         (*
             RTL:
             ------------------itep1  -------------------iten2  -------------------itep2  ------------------iten1
             ~(ite c y x), c, x       ite ~c x y, ~~c, ~x       ~(ite c y x), ~c, y       ite ~c x y, ~c, ~y
             --------------------------------------------res    --------------------------------------------res  ---------asmp
                    ~(ite c y x), c, ite ~c x y                       ~(ite c y x), ~c, ite ~c x y               ite c y x
                    -------------------------------------------------------------------------------------------------------res  
                                                                 ite ~c x y     
         *)
         let b2ai = generate_id () in
         let itep1i = generate_id () in
         let iten2i = generate_id () in
         let resi1 = generate_id () in
         let itep2i = generate_id () in
         let iten1i = generate_id () in
         let resi2 = generate_id () in
         let b2a = [(itep1i, Itep1AST, [Not rhs; c; x], [], []);
                    (iten2i, Iten2AST, [lhs; c; Not x], [], []);
                    (resi1, ResoAST, [Not rhs; c; lhs], [itep1i; iten2i], []);
                    (itep2i, Itep2AST, [Not rhs; Not c; y], [], []);
                    (iten1i, Iten1AST, [lhs; Not c; Not y], [], []);
                    (resi2, ResoAST, [Not rhs; Not c; lhs], [itep2i; iten1i], []);
                    (generate_id (), ResoAST, [lhs], [resi1; resi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c (ite c x y) z <-> ite c x z *)
       | [Eq ((Ite [c; (Ite [c'; x; y] as lhs'); z] as lhs), (Ite [c''; x'; z'] as rhs))] when c = c' && c = c'' && x = x' && z = z' ->
         (*
             LTR:
            -------------------------------------itep2  --------------------itep2  -----------------iten2  ----------------------------itep1  ----------------iten1
            ~(ite c (ite c x y) z), ~c, ite c x y        ~(ite c x y), ~c, x       ite c x z, ~c, ~x       ~(ite c (ite c x y) z), c, z       ite c x z, c, ~z
            ----------------------------------------------------------------------------------------res    ---------------------------------------------------res  -------------------asmp
                                     ~(ite c (ite c x y) z), ~c, ite c x z                                        ~(ite c (ite c x y) z), c, ite c x z             ite c (ite c x y) z
                                     -------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                                    ite c x z
         *)
         let a2bi = generate_id () in
         let itep2i1 = generate_id () in
         let itep2i2 = generate_id () in
         let iten2i = generate_id () in
         let resi1 = generate_id () in
         let itep1i = generate_id () in
         let iten1i = generate_id () in
         let resi2 = generate_id () in
         let a2b = [(itep2i1, Itep2AST, [Not lhs; Not c; lhs'], [], []);
                    (itep2i2, Itep2AST, [Not lhs'; Not c; x], [], []);
                    (iten2i, Iten2AST, [rhs; Not c; Not x], [], []);
                    (resi1, ResoAST, [Not lhs; Not c; rhs], [itep2i1; itep2i2; iten2i], []);
                    (itep1i, Itep1AST, [Not lhs; c; z], [], []);
                    (iten1i, Iten1AST, [rhs; c; Not z], [], []);
                    (resi2, ResoAST, [Not lhs; c; rhs], [itep1i; iten1i], []);
                    (generate_id (), ResoAST, [rhs], [resi1; resi2; a2bi], [])] in
         (*
             RTL:
             -------------------itep2  ------------------iten2 -------------------------------------iten2  --------------------------iten1  ------------------itep1
             ~(ite c x z), ~c, x       ite c x y, ~c, ~x       ite c (ite c x y) z, ~c, ~(ite c x y)       ite c (ite c x y) z, c, ~z       ~(ite c x z), c, z
             ---------------------------------------------------------------------------------------res     ---------------------------------------------------res  ---------asmp
                                    ~(ite c x z), ~c, ite c (ite c x y) z                                           ite c (ite c x y) z, c, ~(ite c x z)            ite c x z
                                    -----------------------------------------------------------------------------------------------------------------------------------------res
                                                                                              ite c (ite c x y) z
         *)
         let b2ai = generate_id () in
         let itep2i = generate_id () in
         let iten2i1 = generate_id () in
         let iten2i2 = generate_id () in
         let resi1 = generate_id () in
         let iten1i = generate_id () in
         let itep1i = generate_id () in
         let resi2 = generate_id () in
         let b2a = [(itep2i, Itep2AST, [Not rhs; Not c; x], [], []);
                    (iten2i1, Iten2AST, [lhs'; Not c; Not x], [], []);
                    (iten2i2, Iten2AST, [lhs; Not c; Not lhs'], [], []);
                    (resi1, ResoAST, [Not rhs; Not c; lhs], [itep2i; iten2i1; iten2i2], []);
                    (iten1i, Iten1AST, [lhs; c; Not z], [], []);
                    (itep1i, Itep1AST, [Not rhs; c; z], [], []);
                    (resi2, ResoAST, [lhs; c; Not rhs], [iten1i; itep1i], []);
                    (generate_id (), ResoAST, [rhs], [resi1; resi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c x (ite c y z) <-> ite c x z *)
       | [Eq ((Ite [c; x; (Ite [c'; y; z] as lhs')] as lhs), (Ite [c''; x'; z'] as rhs))] when c = c' && c = c'' && x = x' && z = z' ->
         (*
             LTR:
             ------------------------------------itep1  ------------------itep1  ----------------iten1  -----------------------------itep2  -----------------iten2
             ~(ite c x (ite c y z)), c, ite c y z       ~(ite c y z), c, z       ite c x z, c, ~z       ~(ite c x (ite c y z)), ~c, x       ite c x z, ~c, ~x
             ------------------------------------------------------------------------------------res    -----------------------------------------------------res   -------------------asmp
                                            ~(ite c x (ite c y z)), c, ite c x z                              ~(ite c x (ite c y z)), ~c, ite c x z                ite c x (ite c y z)
                                            ------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                                               ite c x z
         *)
         let a2bi = generate_id () in
         let itep1i1 = generate_id () in
         let itep1i2 = generate_id () in
         let iten1i = generate_id () in
         let resi1 = generate_id () in
         let itep2i = generate_id () in
         let iten2i = generate_id () in
         let resi2 = generate_id () in
         let a2b = [(itep1i1, Itep1AST, [Not lhs; c; lhs'], [], []);
                    (itep1i2, Itep1AST, [Not lhs'; c; z], [], []);
                    (iten1i, Iten1AST, [rhs; c; Not z], [], []);
                    (resi1, ResoAST, [Not lhs; c; rhs], [itep1i1; itep1i2; iten1i], []);
                    (itep2i, Itep2AST, [Not lhs; Not c; x], [], []);
                    (iten2i, Iten2AST, [rhs; Not c; Not x], [], []);
                    (resi2, ResoAST, [Not lhs; Not c; rhs], [itep2i; iten2i], []);
                    (generate_id (), ResoAST, [rhs], [resi1; resi2; a2bi], [])] in
         (* 
             RTL:
             -------------------itep1  ----------------iten1  ------------------------------------iten1  ---------------------------iten2  -------------------itep2
             ~(ite c x z), c, z        ite c y z, c, ~z       ite c x (ite c y z), c, ~(ite c y z)       ite c x (ite c y z), ~c, ~x       ~(ite c x z), ~c, x
             -------------------------------------------------------------------------------------res    -----------------------------------------------------res  ---------asmp
                                      ~(ite c x z), c, ite c x (ite c y z)                                     ite c x (ite c y z), ~c, ~(ite c x z)               ite c x z
                                      --------------------------------------------------------------------------------------------------------------------------------------res
                                                                                             ite c x (ite c y z)
         *)
         let b2ai = generate_id () in
         let itep1i = generate_id () in
         let iten1i1 = generate_id () in
         let iten1i2 = generate_id () in
         let resi1 = generate_id () in
         let iten2i = generate_id () in
         let itep2i = generate_id () in
         let resi2 = generate_id () in
         let b2a = [(itep1i, Itep1AST, [Not rhs; c; z], [], []);
                    (iten1i1, Iten1AST, [lhs'; c; Not z], [], []);
                    (iten1i2, Iten1AST, [lhs; c; Not lhs'], [], []);
                    (resi1, ResoAST, [Not rhs; c; lhs], [itep1i; iten1i1; iten1i2], []);
                    (iten2i, Iten2AST, [lhs; Not c; Not x], [], []);
                    (itep2i, Itep2AST, [Not rhs; Not c; x], [], []);
                    (resi2, ResoAST, [lhs; Not c; Not rhs], [iten2i; itep2i], []);
                    (generate_id (), ResoAST, [lhs], [resi1; resi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c T F <-> c *)
       | [Eq ((Ite [c; True; False] as lhs), (c' as rhs))] when c = c' ->
         (*
             LTR:
             ------------------itep1  ---F  ----------asmp
             ~(ite c T F), c, F       ~F    ite c T F
             ----------------------------------------res
                                 c
         *)
         let a2bi = generate_id () in
         let itep1i = generate_id () in
         let fi = generate_id () in
         let a2b = [(itep1i, Itep1AST, [Not lhs; c; False], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [rhs], [itep1i; fi; a2bi], [])] in
         (*
             RTL:
             -----------------iten2  ---T  ---asmp
             ite c T F, ~c, ~T        T     c
             --------------------------------res
                        ite c T F
         *)
         let b2ai = generate_id () in
         let iten2i = generate_id () in
         let ti = generate_id () in
         let b2a = [(iten2i, Iten2AST, [lhs; Not c; Not True], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [lhs], [iten2i; ti; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c F T <-> ~c *)
       | [Eq ((Ite [c; False; True] as lhs), (Not c' as rhs))] when c = c' ->
         (*
             LTR:
             --------------------itep2  ---F  ----------asmp
             ~(ite c F T), ~c, F         ~F   ite c F T
             -------------------------------------------res
                                ~c
         *)
         let a2bi = generate_id () in
         let itep2i = generate_id () in
         let fi = generate_id () in
         let a2b = [(itep2i, Itep2AST, [Not lhs; Not c; False], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [rhs], [itep2i; fi; a2bi], [])] in
         (*
             RTL:
             ----------------iten1  ---T  ---asmp
             ite c F T, c, ~T        T    ~c
             -------------------------------res
                       ite c F T
         *)
         let b2ai = generate_id () in
         let iten1i = generate_id () in
         let ti = generate_id () in
         let b2a = [(iten1i, Iten1AST, [lhs; c; Not True], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [lhs], [iten1i; ti; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c T x <-> c v x *)
       | [Eq ((Ite [c; True; x] as lhs), (Or [c'; x'] as rhs))] when c = c' && x = x' ->
         (*
             LTR:
             ------------------itep1  ---------orn  ---------orn ---------asmp
             ~(ite c T x), c, x       c v x, ~c     c v x, ~x    ite c T x    
             ---------------------------------------------------------------res
                                        c v x
         *)
         let a2bi = generate_id () in
         let itep1i = generate_id () in
         let orni1 = generate_id () in
         let orni2 = generate_id () in
         let a2b = [(itep1i, Itep1AST, [Not lhs; c; x], [], []);
                    (orni1, OrnAST, [rhs; Not c], [], ["0"]);
                    (orni2, OrnAST, [rhs; Not x], [], ["1"]);
                    (generate_id (), ResoAST, [rhs], [itep1i; orni1; orni2; a2bi], [])] in
         (*
             RTL:
             --------------orp  -----------------iten1  -----------------iten2  ---T  -----asmp
             ~(c v x), c, x     ite c T x, c, ~x        ite c T x, ~c, ~T        T    c v x
             ------------------------------------------------------------------------------res
                                              ite c T x
             
         *)
         let b2ai = generate_id () in
         let orpi = generate_id () in
         let iten1i = generate_id () in
         let iten2i = generate_id () in
         let ti = generate_id () in
         let b2a = [(orpi, OrpAST, [Not rhs; c; x], [], []);
                    (iten1i, Iten1AST, [lhs; c; Not x], [], []);
                    (iten2i, Iten2AST, [lhs; Not c; Not True], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [lhs], [orpi; iten1i; iten2i; ti; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c x F <-> c ^ x *)
       | [Eq ((Ite [c; x; False] as lhs), (And [c'; x'] as rhs))] when c = c' && x = x' ->
         (*
             LTR:
             ---------------andn  -------------------itep2  ------------------itep1  ---F  ---------asmp
             c ^ x, ~c, ~x        ~(ite c x F), ~c, x       ~(ite c x F), c, F        ~F    ite c x F
             -------------------------------------------------------------------------------------res
                                                    c ^ x
         *)
         let a2bi = generate_id () in
         let andni = generate_id () in
         let itep2i = generate_id () in
         let itep1i = generate_id () in
         let fi = generate_id () in
         let a2b = [(andni, AndnAST, [rhs; Not c; Not x], [], []);
                    (itep2i, Itep2AST, [Not lhs; Not c; x], [], []);
                    (itep1i, Itep1AST, [Not lhs; c; False], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [rhs], [andni; itep2i; itep1i; fi; a2bi], [])] in
         (*
             RTL:
             -----------------iten2  -----------andp  -----------andp  -----asmp
             ite c x F, ~c, ~x       ~(c ^ x), c      ~(c ^ x), x      c ^ x
             ---------------------------------------------------------------res
                                       ite c x F
            
            ------------------iten1 -----------andp
            ite c x F, ~c , ~x      ~(c ^ x), c
            ------------------------------------res -----------andp
                  ite c x F, ~x, ~(c ^ x)           ~(c ^ x), x
                  ---------------------------------------------res  -----asmp
                              ite c x F, ~(c ^ x)                   c ^ x
                              -------------------------------------------res
                                                ite c x F
         *)
         let b2ai = generate_id () in
         let iten1i = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let resi1 = generate_id () in
         let resi2 = generate_id () in
         let b2a = [(iten1i, Iten2AST, [lhs; Not c; Not x], [], []);
                    (andpi1, AndpAST, [Not rhs; c], [], ["0"]);
                    (resi1, ResoAST, [lhs; Not rhs; Not x], [iten1i; andpi1], []);
                    (andpi2, AndpAST, [Not rhs; x], [], ["1"]);
                    (resi2, ResoAST, [lhs; Not rhs], [resi1; andpi2], []);
                    (generate_id (), ResoAST, [lhs], [resi2; b2ai], [])] in
                    (*(generate_id (), ResoAST, [lhs], [iten1i; andpi1; andpi2; b2ai], [])] in*)
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c F x <-> ~c ^ x *)
       | [Eq ((Ite [c; False; x] as lhs), (And [Not c'; x'] as rhs))] when c = c' && x = x' ->
         (*
             LTR:
             ---------------andn ------------------itep1  -------------------itep2  ---F  ---------asmp
             ~c ^ x, ~~c, ~x     ~(ite c F x), c, x       ~(ite c F x), ~c, F        ~F   ite c F x
             --------------------------------------------------------------------------------------res
                                                  ~c ^ x
         *)
         let a2bi = generate_id () in
         let andni = generate_id () in
         let itep1i = generate_id () in
         let itep2i = generate_id () in
         let fi = generate_id () in
         let a2b = [(andni, AndnAST, [rhs; c; Not x], [], []);
                    (itep1i, Itep1AST, [Not lhs; c; x], [], []);
                    (itep2i, Itep2AST, [Not lhs; Not c; False], [], []);
                    (fi, FalsAST, [Not False], [], []);
                    (generate_id (), ResoAST, [rhs], [andni; itep1i; itep2i; fi; a2bi], [])] in
         (*
             RTL:
             ----------------iten1  -------------andp  --------------andp  ------asmp
             ite c F x, c, ~x       ~(~c ^ x), ~c        ~(~c ^ x), x      ~c ^ x
            ---------------------------------------------------------------------res
                                          ite c F x
         *)
         let b2ai = generate_id () in
         let iten1i = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let b2a = [(iten1i, Iten1AST, [lhs; c; Not x], [], []);
                    (andpi1, AndpAST, [rhs; Not c], [], ["0"]);
                    (andpi2, AndpAST, [rhs; x], [], ["1"]);
                    (generate_id (), ResoAST, [lhs], [iten1i; andpi1; andpi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c x T <-> ~c v x *)
       | [Eq ((Ite [c; x; True] as lhs), (Or [Not c'; x'] as rhs))] when c = c' && x = x' ->
         (*
             LTR:
             -------------------itep2  -----------orn  ----------orn  ---------asmp
             ~(ite c x T), ~c, x       ~c v x, ~~c     ~c v x, ~x     ite c x T
             ------------------------------------------------------------------res
                                          ~c v x
         *)
         let a2bi = generate_id () in
         let itep2i = generate_id () in
         let orni1 = generate_id () in
         let orni2 = generate_id () in
         let a2b = [(itep2i, Itep2AST, [Not lhs; Not c; x], [], []);
                    (orni1, OrnAST, [rhs; c], [], ["0"]);
                    (orni2, OrnAST, [rhs; Not x], [], ["1"]);
                    (generate_id (), ResoAST, [rhs], [itep2i; orni1; orni2; a2bi], [])] in
         (*
             ----------------orp ------asmp  -----------------iten2  -----------------iten1  ---true
             ~(~c v x), ~c, x    ~c v x      ite c x T, ~c, ~x       ite c x T, c, ~T         T
             ----------------------------------------------------------------------------------res    
                                                   ite c x T
         *)
         let b2ai = generate_id () in
         let orpi = generate_id () in
         let iten2i = generate_id () in
         let iten1i = generate_id () in
         let ti = generate_id () in
         let b2a = [(orpi, OrpAST, [Not rhs; Not c; x], [], []);
                    (iten2i, Iten2AST, [lhs; Not c; Not x], [], []);
                    (iten1i, Iten1AST, [lhs; c; Not True], [], []);
                    (ti, TrueAST, [True], [], []);
                    (generate_id (), ResoAST, [lhs], [orpi; b2ai; iten2i; iten1i; ti], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
      | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for ite_simplify at id "^i^" |"))
      | _ -> raise (Debug ("| process_simplify: expecting ite_simplify to derive a singleton equivalence at id "^i^" |")))
  (* x <-> y *)
  | (i, BoolsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* ~(x -> y) <-> (x ^ ~y) *)
       | [Eq ((Not (Imp [x; y]) as lhs), (And [a; Not b] as rhs))] when (x = a && y = b) ->
         (*
             LTR:
                                 ---------asmp  -----------impn1  ---------asmp   ------------impn2
                                 ~(x -> y)      (x -> y), x       ~(x -> y)       (x -> y), ~y
             ---------------andn --------------------------res    ----------------------------res     
             x ^ ~y, ~x, ~~y                  x                                ~y
             --------------------------------------------------------------------res
                                             x ^ ~y
         *)
         let a2bi = generate_id () in
         let impn1i = generate_id () in
         let impn2i = generate_id () in
         let res_1i = generate_id () in
         let res_2i = generate_id () in
         let andni = generate_id () in
         let a2b = [(impn1i, Impn1AST, [Imp [x;y]; x], [], []);
                    (res_1i, ResoAST, [x], [impn1i;a2bi], []);
                    (impn2i, Impn2AST, [Imp [x;y]; Not y], [], []);
                    (res_2i, ResoAST, [Not y], [impn2i;a2bi], []);
                    (andni, AndnAST, [And [x;Not y]; Not x; Not (Not y)], [], []);
                    (generate_id (), ResoAST, [rhs], [andni;res_1i;res_2i], [])] in
         (*
             RTL:
                                    -------asmp  ------------andp      ------asmp    -------------andp
                                    x ^ ~y       ~(x ^ ~y), x          x ^ ~y        ~(x ^ ~y), ~y
             ----------------impp   -------------------------res       ---------------------------res    
             ~(x -> y), ~x, y                   x                                   ~y                   
             -------------------------------------------------------------------------res
                                             ~(x -> y)
         *)
         let b2ai = generate_id () in
         let andp_1i = generate_id () in
         let res_3i = generate_id () in
         let andp_2i = generate_id () in
         let res_4i = generate_id () in
         let imppi = generate_id () in
         let b2a = [(andp_1i, AndpAST, [Not rhs; x], [], ["0"]);
                    (res_3i, ResoAST, [x], [andp_1i;b2ai], []);
                    (andp_2i, AndpAST, [Not rhs; Not y], [], ["1"]);
                    (res_4i, ResoAST, [Not y], [andp_2i;b2ai], []);
                    (imppi, ImppAST, [lhs; Not x; y], [], []);
                    (generate_id (), ResoAST, [lhs], [imppi;res_3i;res_4i], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ~(x v y) <-> (~x ^ ~y) *)
       | [Eq ((Not (Or [x;y]) as lhs), (And [Not a;Not b] as rhs))] when (x = a && y = b) ->
         (*
            LTR:
                                    --------asmp  ---------orn      --------asmp  ---------orn
                                    ~(x v y)      x v y, ~x         ~(x v y)      x v y, ~y
            -----------------andn   -----------------------res      -----------------------res    
            ~x ^ ~y, ~~x, ~~y                 ~x                               ~y
            ---------------------------------------------------------------------res
                                             ~x ^ ~y
         *)
         let a2bi = generate_id () in
         let orn_1i = generate_id () in
         let res_1i = generate_id () in
         let orn_2i = generate_id () in
         let res_2i = generate_id () in
         let andni = generate_id () in
         let a2b = [(orn_1i, OrnAST, [Or [x;y]; Not x], [], ["0"]);
                    (res_1i, ResoAST, [Not x], [orn_1i;a2bi], []);
                    (orn_2i, OrnAST, [Or [x;y]; Not y], [], ["1"]);
                    (res_2i, ResoAST, [Not y], [orn_2i;a2bi], []);
                    (andni, AndnAST, [rhs; Not x; Not y], [], []);
                    (generate_id (), ResoAST, [rhs], [andni;res_1i;res_2i], [])] in
         (*
            RTL:
                              -------asmp   --------------andp      -------asmp   --------------andp
                              ~x ^ ~y       ~(~x ^ ~y), ~x          ~x ^ ~y       ~(~x ^ ~y), ~y
            --------------orp ----------------------------res       ------------------------------res
            ~(x v y), x, y                ~x                                      ~y
            ------------------------------------------------------------------------res
                                             ~(x v y)
         *)
         let b2ai = generate_id () in
         let andp_1i = generate_id () in
         let res_3i = generate_id () in
         let andp_2i = generate_id () in
         let res_4i = generate_id () in
         let orpi = generate_id () in
         let b2a = [(andp_1i, AndpAST, [Not rhs; Not x], [], ["0"]);
                    (res_3i, ResoAST, [Not x], [andp_1i;b2ai], []);
                    (andp_2i, AndpAST, [Not rhs; Not y], [], ["1"]);
                    (res_4i, ResoAST, [Not y], [andp_2i;b2ai], []);
                    (orpi, OrpAST, [lhs; x; y], [], []);
                    (generate_id (), ResoAST, [lhs], [orpi;res_3i;res_4i], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ~(x ^ y) <-> (~x v ~y) *)
       | [Eq ((Not (And [x;y]) as lhs), (Or [Not a;Not b] as rhs))] when (x = a && y = b) ->
         (*
            LTR:
            ---------------andn  --------asmp   ------------orn  ------------orn
            (x ^ y), ~x, ~y      ~(x ^ y)       ~x v ~y, ~~x     ~x v ~y, ~~y
            ----------------------------------------------------------------res
                                         ~x v ~y
         *)
         let a2bi = generate_id () in
         let andni = generate_id () in
         let orni1 = generate_id () in
         let orni2 = generate_id () in
         let a2b = [(andni, AndnAST, [And [x;y]; Not x; Not y], [], []);
                    (orni1, OrnAST, [rhs; x], [], ["0"]);
                    (orni2, OrnAST, [rhs; y], [], ["1"]);
                    (generate_id (), ResoAST, [rhs], [andni; a2bi; orni1; orni2], [])] in
         (*
            RTL:
            ------------------orp   -------asmp -----------andp   -----------andp
            ~(~x v ~y), ~x, ~y      ~x v ~y     ~(x ^ y), x       ~(x ^ y), y
            -----------------------------------------------------------------res
                                         ~(x ^ y)
         *)
         let b2ai = generate_id () in
         let orpi = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let b2a = [(orpi, OrpAST, [Not rhs; Not x; Not y], [], []);
                    (andpi1, AndpAST, [lhs; x], [], ["0"]);
                    (andpi2, AndpAST, [lhs; y], [], ["1"]);
                    (generate_id (), ResoAST, [lhs], [orpi; b2ai; andpi1; andpi2], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x -> (y -> z)) <-> ((x ^ y) -> z) *)
       | [Eq ((Imp [x; Imp [y; z]] as lhs), (Imp [And [a; b]; c] as rhs))] when x = a && y = b && z = c ->
         (*
            LTR:
            ----------------------------impp -------------asmp   ---------------impp  -----------andp -----------andp  ----------------impn2   -------------------impn1
            ~(x -> (y -> z)), ~x, y -> z     x -> (y -> z)       ~(y -> z), ~y, z     ~(x ^ y), x     ~(x ^ y), y      (x ^ y) -> z, ~z        (x ^ y) -> z, x ^ y     
            -------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                       (x ^ y) -> z
                                                                             
         *)
         let a2bi = generate_id () in
         let imppi1 = generate_id () in
         let imppi2 = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let impn2i1 = generate_id () in
         let impn1i1 = generate_id () in
         let a2b = [(imppi1, ImppAST, [Not lhs; Not x; Imp [y; z]], [], []);
                    (imppi2, ImppAST, [Not (Imp [y; z]); Not y; z], [], []);
                    (andpi1, AndpAST, [Not (And [x; y]); x], [], ["0"]);
                    (andpi2, AndpAST, [Not (And [x; y]); y], [], ["1"]);
                    (impn2i1, Impn2AST, [Imp [And [x; y]; z]; Not z], [], []);
                    (impn1i1, Impn1AST, [Imp [And [x; y]; z]; And [x; y]], [], []);
                    (generate_id (), ResoAST, [rhs], [imppi1; a2bi; imppi2; andpi1; andpi2; impn2i1; impn1i1], [])] in
         (*
            RTL:
            --------------------------impp  ----------asmp  ---------------andn  ----------impn2   ------------------impn1 ----------impn1   ------------------------impn2
            ~(x ^ y -> z), ~(x ^ y), z      x ^ y -> z      (x ^ y), ~x, ~y      y -> z, ~z         x -> (y -> z), x        y -> z, y        x -> (y -> z), ~(y -> z)
            ---------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                    x -> (y -> z)
         *)
         let b2ai = generate_id () in
         let imppi3 = generate_id () in
         let andni = generate_id () in
         let impn1i2 = generate_id () in
         let impn1i3 = generate_id () in
         let impn2i2 = generate_id () in
         let impn2i3 = generate_id () in
         let b2a = [(imppi3, ImppAST, [Not rhs; Not (And [x; y]); z], [], []);
                    (andni, AndnAST, [And [x; y]; Not x; Not y], [], []);
                    (impn2i2, Impn2AST, [Imp [y; z]; Not z], [], []);
                    (impn1i2, Impn1AST, [lhs; x], [], []);
                    (impn1i3, Impn1AST, [Imp [y; z]; y], [], []);
                    (impn2i3, Impn2AST, [lhs; Not (Imp [y; z])], [], []);
                    (generate_id (), ResoAST, [lhs], [imppi3; b2ai; andni; impn2i2; impn1i2; impn1i3; impn2i3], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ((x -> y) -> y) <-> (x v y) *)
       | [Eq ((Imp [Imp [x;y]; n] as lhs), (Or [a;b]as rhs))] when y = n && x = a && y = b ->
         (*
            LTR:
            -------------asmp   ------------------------------impp   ---------impn1 ---------orn   ---------orn
            (x -> y) -> y       ~((x -> y) -> y), ~(x -> y), y       x -> y, x      x v y, ~x      x v y, ~y
            ------------------------------------------------------------------------------------------------res
                                                        x v y
         *)
         let a2bi = generate_id () in
         let imppi1 = generate_id () in
         let impni1 = generate_id () in
         let orni1 = generate_id () in
         let orni2 = generate_id () in
         let a2b = [(imppi1, ImppAST, [Not lhs; Not (Imp [x;y]); y], [], []);
                    (impni1, Impn1AST, [Imp [x;y]; x], [], []);
                    (orni1, OrnAST, [rhs; Not x], [], ["0"]);
                    (orni2, OrnAST, [rhs; Not y], [], ["1"]);
                    (generate_id (), ResoAST, [rhs], [a2bi; imppi1; impni1; orni1; orni2], [])] in
         (*
            RTL:
            -----asmp  ---------------orp ----------------impp ---------------impn2 ---------------------impn1
            x v y      ~(x v y), x, y      ~(x -> y), ~x, y    (x -> y) -> y, ~y    (x -> y) -> y, x -> y
            ---------------------------------------------------------------------------------------------res
                                                      (x -> y) -> y
         *)
         let b2ai = generate_id () in
         let orpi = generate_id () in
         let imppi2 = generate_id () in
         let impni2 = generate_id () in
         let impni3 = generate_id () in
         let b2a = [(orpi, OrpAST, [Not rhs; x; y], [], []);
                    (imppi2, ImppAST, [Not (Imp [x;y]); Not x; y], [], []);
                    (impni2, Impn2AST, [lhs; Not y], [], []);
                    (impni3, Impn1AST, [lhs; Imp [x;y]], [], []);
                    (generate_id (), ResoAST, [lhs], [b2ai; orpi; imppi2; impni2; impni3], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* (x ^ (x -> y)) <-> (x ^ y) *)
       | [Eq ((And [x; Imp [m; y]] as lhs), (And [a;b] as rhs))] when x = m && x = a && y = b ->
         (*
            LTR:
            -----------------------andp  ----------------impp  -------------andn ------------------andp  ------------asmp
            ~(x ^ (x -> y)), x -> y      ~(x -> y), ~x, y      x ^ y, ~x, ~y     ~(x ^ (x -> y)), x      x ^ (x -> y)
            ----------------------------------------------------------------------------------------------------------res
                                                               x ^ y
         *)
         let a2bi = generate_id () in
         let andpi1 = generate_id () in
         let imppi = generate_id () in
         let andni = generate_id () in
         let andpi2 = generate_id () in
         let a2b = [(andpi1, AndpAST, [Not lhs; Imp [x; y]], [], ["1"]);
                    (imppi, ImppAST, [Not (Imp [x; y]); Not x; y], [], []);
                    (andni, AndnAST, [rhs; Not x; Not y], [], []);
                    (andpi2, AndpAST, [Not lhs; x], [], ["0"]);
                    (generate_id (), ResoAST, [rhs], [andpi1; imppi; andni; andpi2; a2bi], [])] in
         (*
            RTL:
            ---------------------------andn  ----------impn2   -----------andp  -----------andp -----asmp
            x ^ (x -> y), ~x, ~(x -> y)      x -> y, ~y        ~(x ^ y), x      ~(x ^ y), y     x ^ y
            -----------------------------------------------------------------------------------------res  
                                                  x ^ (x -> y)                                                               
         *)
         let b2ai = generate_id () in
         let impni = generate_id () in
         let andni = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let b2a = [(andni, AndnAST, [lhs; Not x; Not (Imp [x;y])], [], []);
                    (impni, Impn2AST, [Imp [x; y]; Not y], [], []);
                    (andpi1, AndpAST, [Not rhs; x], [], ["0"]);
                    (andpi2, AndpAST, [Not rhs; y], [], ["1"]);
                    (generate_id (), ResoAST, [lhs], [impni; andni; andpi1; andpi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ((x -> y) ^ x) <-> (x ^ y) *)
       | [Eq ((And [Imp [m; y]; x] as lhs), (And [a;b] as rhs))] when x = m && x = a && y = b ->
         (*
            LTR:
            -----------------------andp  ----------------impp  -------------andn ------------------andp  ------------asmp
            ~((x -> y) ^ x), x -> y      ~(x -> y), ~x, y      x ^ y, ~x, ~y     ~((x -> y) ^ x), x      (x -> y) ^ x
            ----------------------------------------------------------------------------------------------------------res
                                                              x ^ y
         *)
         let a2bi = generate_id () in
         let andpi1 = generate_id () in
         let imppi = generate_id () in
         let andni = generate_id () in
         let andpi2 = generate_id () in
         let a2b = [(andpi1, AndpAST, [Not lhs; Imp [x;y]], [], ["0"]);
                    (imppi, ImppAST, [Not (Imp [x;y]); Not x; y], [], []);
                    (andni, AndnAST, [rhs; Not x; Not y], [], []);
                    (andpi2, AndpAST, [Not lhs; x], [], ["1"]);
                    (generate_id (), ResoAST, [rhs], [andpi1; imppi; andni; andpi2; a2bi], [])] in
         (*
            RTL:
            ---------------------------andn  ----------impn2   -----------andp  -----------andp -----asmp
            (x -> y) ^ x, ~(x -> y), ~x      x -> y, ~y        ~(x ^ y), x      ~(x ^ y), y     x ^ y
            -----------------------------------------------------------------------------------------res
                                                     (x -> y) ^ x
         *)
         let b2ai = generate_id () in
         let impni = generate_id () in
         let andni = generate_id () in
         let andpi1 = generate_id () in
         let andpi2 = generate_id () in
         let b2a = [(impni, Impn2AST, [Imp [x; y]; Not y], [], []);
                    (andni, AndnAST, [lhs; Not (Imp [x;y]); Not x], [], []);
                    (andpi1, AndpAST, [Not rhs; x], [], ["0"]);
                    (andpi2, AndpAST, [Not rhs; y], [], ["1"]);
                    (generate_id (), ResoAST, [lhs], [impni; andni; andpi1; andpi2; b2ai], [])] in
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
      | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for bool_simplify at id "^i^" |"))
      | _ -> raise (Debug ("| process_simplify: expecting bool_simplify to derive a singleton equivalence at id "^i^" |")))
  | (i, ConndefAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* x xor y <-> (~x ^ y) v (x ^ ~y) *)
       | [Eq ((Xor [x; y] as lhs), (Or [And [Not a; b]; And [c; Not d]] as rhs))] when x = a && x = c && y = b && y = d ->
       (*
           LTR:
           -----------------------------orn  ---------------andn  ----------------xorp1   ------------------------------orn  ---------------andn  ------------------xorp2   
           (~x ^ y) v (x ^ ~y), ~(x ^ ~y)    x ^ ~y, ~x, ~~y       ~(x xor y), x, y       (~x ^ y) v (x ^ ~y), ~(~x ^ y)     ~x ^ y, ~~x, ~y      ~(x xor y), ~x, ~y          
           ------------------------------------------------------------------------res    --------------------------------------------------------------------------res    -------asmp
                               (~x ^ y) v (x ^ y), ~(x xor y), y                                           (~x ^ y) v (x ^ ~y), ~(x xor y), ~y                             x xor y
                            ------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                          (~x ^ y) v (x ^ ~y)
       *)
       let a2bi = generate_id () in
       let orni1 = generate_id () in
       let andni1 = generate_id () in
       let xorp1i = generate_id () in
       let resi1 = generate_id () in
       let orni2 = generate_id () in
       let andni2 = generate_id () in
       let xorp2i = generate_id () in
       let resi2 = generate_id () in
       let a2b = [(orni1, OrnAST, [rhs; Not (And [x; Not y])], [], ["1"]);
                  (andni1, AndnAST, [And [x; Not y]; Not x; y], [], []);
                  (xorp1i, Xorp1AST, [Not lhs; x; y], [], []);
                  (resi1, ResoAST, [rhs; Not lhs; y], [orni1; andni1; xorp1i], []);
                  (orni2, OrnAST, [rhs; Not (And [Not x; y])], [], ["0"]);
                  (andni2, AndnAST, [And [Not x; y]; x; Not y], [], []);
                  (xorp2i, Xorp2AST, [Not lhs; Not x; Not y], [], []);
                  (resi2, ResoAST, [rhs; Not lhs; Not y], [orni2; andni2; xorp2i], []);
                  (generate_id (), ResoAST, [rhs], [resi1; resi2; a2bi], [])] in
       (*     
           RTL:
                                                                                 --------------xorn1  -------------andp  ------------andp  --------------xorn2  -------------andp  -------------andp
                                                                                 x xor y, x, ~y       ~(~x ^ y), ~x      ~(~x ^ y), y      x xor y, ~x, y       ~(x ^ ~y), x        ~(x ^ ~y), ~y
           -------------------asmp  ---------------------------------------orp  ----------------------------------------------------res   ------------------------------------------------------res
           (~x ^ y) v (x ^ ~y)      ~((~x ^ y) v (x ^ ~y)), ~x ^ y, x ^ ~y                       x xor y, ~(~x ^ y)                                        x xor y, ~(x ^ ~y)
           ------------------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                         x xor y
       *)
       let b2ai = generate_id () in
       let andpi1 = generate_id () in
       let xorn1i = generate_id () in
       let andpi2 = generate_id () in
       let resi1 = generate_id () in
       let andpi3 = generate_id () in
       let xorn2i = generate_id () in
       let andpi4 = generate_id () in
       let resi2 = generate_id () in
       let orpi = generate_id () in
       let b2a = [(orpi, OrpAST, [Not rhs; And [Not x; y]; And [x; Not y]], [], []);
                  (xorn1i, Xorn1AST, [lhs; x; Not y], [], []);           
                  (andpi1, AndpAST, [Not (And [Not x; y]); Not x], [], ["0"]);
                  (andpi2, AndpAST, [Not (And [Not x; y]); y], [], ["1"]);
                  (resi1, ResoAST, [lhs; Not (And [Not x; y])], [xorn1i; andpi1; andpi2], []);
                  (xorn2i, Xorn2AST, [lhs; Not x; y], [], []);
                  (andpi3, AndpAST, [Not (And [x; Not y]); x], [], ["0"]);
                  (andpi4, AndpAST, [Not (And [x; Not y]); Not y], [], ["1"]);
                  (resi2, ResoAST, [lhs; Not (And [x; Not y])], [xorn2i; andpi3; andpi4], []);
                  (generate_id (), ResoAST, [lhs], [b2ai; orpi; resi1; resi2], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* x <-> y <-> (x -> y) ^ (y -> x) *)
       | [Eq ((Eq (x, y) as lhs), (And [Imp [a;b]; Imp [d;c]] as rhs))] when x = a && x = c && y = b && y = d ->
       (*
           LTR:
                                                             ------------------eqp1  ---------impn1  ----------impn2  ------------------eqp2  ---------impn1  ----------impn2
                                                             ~(x <-> y), x , ~y      y -> x, y       y -> x, ~x       ~(x <-> y), ~x , y      x -> y, x       x -> y, ~y
           -----------------------------------------andn     --------------------------------------------------res    --------------------------------------------------res  -------asmp          
           (x -> y) ^ (y -> x), ~(x -> y), ~(y -> x)                        ~(x <-> y), y -> x                                       ~(x <-> y), x -> y                      x <-> y
           -------------------------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                    (x -> y) ^ (y -> x)
       *)
       let a2bi = generate_id () in
       let eqp1i = generate_id () in
       let impn1i1 = generate_id () in
       let impn2i1 = generate_id () in
       let resi1 = generate_id () in
       let eqp2i = generate_id () in
       let impn1i2 = generate_id () in
       let impn2i2 = generate_id () in
       let resi2 = generate_id () in
       let andni = generate_id () in
       let a2b = [(andni, AndnAST, [rhs; Not (Imp [x; y]); Not (Imp [y; x])], [], []);
                  (eqp1i, Equp1AST, [Not lhs; x; Not y], [], []);
                  (impn1i1, Impn1AST, [Imp [y; x]; y], [], []);
                  (impn2i1, Impn2AST, [Imp [y; x]; Not x], [], []);
                  (resi1, ResoAST, [Not lhs; Imp [y; x]], [eqp1i; impn1i1; impn2i1], []);
                  (eqp2i, Equp2AST, [Not lhs; Not x; y], [], []);
                  (impn1i2, Impn1AST, [Imp [x; y]; x], [], []);
                  (impn2i2, Impn2AST, [Imp [x; y]; Not y], [], []);
                  (resi2, ResoAST, [Not lhs; Imp [x; y]], [eqp2i; impn1i2; impn2i2], []);
                  (generate_id (), ResoAST, [rhs], [andni; resi1; resi2; a2bi], [])] in
       (*
           RTL:
           ------------------------------andp  ----------------impp  -------------eqn2  ------------------------------andp  ----------------impp  ----------------eqn1
           ~((x -> y) ^ (y -> x)), x -> y      ~(x -> y), ~x, y      x <-> y, x, y      ~((x -> y) ^ (y -> x)), y -> x      ~(y -> x), ~y, x      x <-> y, ~x, ~y
           -----------------------------------------------------------------------res   -------------------------------------------------------------------------res  -------------------asmp
                              ~((x -> y) ^ (y -> x)), x <-> y, y                                           ~((x -> y) ^ (y -> x)), x <-> y, ~y                        (x -> y) ^ (y -> x)
                              -----------------------------------------------------------------------------------------------------------------------------------------------------------res
                                                                                               x <-> y
       *)
       let b2ai = generate_id () in
       let andpi1 = generate_id () in
       let imppi1 = generate_id () in
       let eqn2i = generate_id () in
       let resi1 = generate_id () in
       let andpi2 = generate_id () in
       let imppi2 = generate_id () in
       let eqn1i = generate_id () in
       let resi2 = generate_id () in
       let b2a = [(andpi1, AndpAST, [Not rhs; Imp [x; y]], [], ["0"]);
                  (imppi1, ImppAST, [Not (Imp [x; y]); Not x; y], [], []);
                  (eqn2i, Equn2AST, [lhs; x; y], [], []);
                  (resi1, ResoAST, [Not rhs; lhs; y], [andpi1; imppi1; eqn2i], []);
                  (andpi2, AndpAST, [Not rhs; Imp [y; x]], [], ["1"]);
                  (imppi2, ImppAST, [Not (Imp [y; x]); Not y; x], [], []);
                  (eqn1i, Equn1AST, [lhs; Not x; Not y], [], []);
                  (resi2, ResoAST, [Not rhs; lhs; Not y], [andpi2; imppi2; eqn1i], []);
                  (generate_id (), ResoAST, [lhs], [resi1; resi2; b2ai], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ite c x y <-> (c -> x) ^ (~c -> y) *)
       | [Eq ((Ite [c;x;y] as lhs), (And [Imp [c'; a]; Imp [Not c''; b]] as rhs))] when c = c' && c = c'' && x = a && y = b ->
       (*
           LTR:
                                                            ------------------itep1  -----------impn1  -----------impn2  -------------------itep2  ---------impn1  ----------impn2
                                                            ~(ite c x y), c, y       ~c -> y, ~c       ~c -> y, ~y       ~(ite c x y), ~c, x       c -> x, c       c -> x, ~x
           -------------------------------------------andn  ------------------------------------------------------res    ------------------------------------------------------res  ---------asmp
           (c -> x) ^ (~c -> y), ~(c -> x), ~(~c -> y)                  ~(ite c x y), ~c -> y                                        ~(ite c x y), c -> x                           ite c x y
           ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
                                                                                      (c -> x) ^ (~c -> y)
       *)
       let a2bi = generate_id () in
       let itepi1 = generate_id () in
       let impni1 = generate_id () in
       let impni2 = generate_id () in
       let resi1 = generate_id () in
       let itepi2 = generate_id () in
       let impni3 = generate_id () in
       let impni4 = generate_id () in
       let resi2 = generate_id () in 
       let andni = generate_id () in
       let a2b = [(itepi1, Itep1AST, [Not lhs; c; y], [], []);
                  (impni1, Impn1AST, [Imp [Not c; y]; Not c], [], []);
                  (impni2, Impn2AST, [Imp [Not c; y]; Not y], [], []);
                  (resi1, ResoAST, [Not lhs; Imp [Not c; y]], [itepi1; impni1; impni2], []);
                  (itepi2, Itep2AST, [Not lhs; Not c; x], [], []);
                  (impni3, Impn1AST, [Imp [c; x]; c], [], []);
                  (impni4, Impn2AST, [Imp [c; x]; Not x], [], []);
                  (resi2, ResoAST, [Not lhs; Imp [c; x]], [itepi2; impni3; impni4], []);
                  (andni, AndnAST, [rhs; Not (Imp [c; x]); Not (Imp [Not c; y])], [], []);
                  (generate_id (), ResoAST, [rhs], [andni; resi1; resi2; a2bi], [])] in
       (*
           RTL:
           ----------------iten1  ------------------impp  -----------------iten2  ----------------impp
           ite c x y, c, ~y       ~(~c -> y), ~~c, y      ite c x y, ~c, ~x       ~(c -> x), ~c, x
           -----------------------------------------res   -----------------------------------------res
                   ite c x y, c, ~(~c -> y)                       ite c x y, ~c, ~(c -> x)
                   -----------------------------------------------------------------------res  -------------------------------andp  --------------------------------andp  --------------------asmp
                                     ite c x y, ~(~c -> y), ~(c -> x)                          ~((c -> x) ^ (~c -> y)), c -> x      ~((c -> x) ^ (~c -> y)), ~c -> y      (c -> x) ^ (~c -> y)
                                  res---------------------------------------------------------------------------------------------------------------------------------------------------------
                                                                                                        ite c x y
       *)
       let b2ai = generate_id () in
       let iteni1 = generate_id () in
       let imppi1 = generate_id () in
       let resi1 = generate_id () in
       let iteni2 = generate_id () in
       let imppi2 = generate_id () in
       let resi2 = generate_id () in
       let andpi1 = generate_id () in
       let andpi2 = generate_id () in
       let b2a = [(iteni1, Iten1AST, [lhs; c; Not y], [], []);
                  (imppi1, ImppAST, [Not (Imp [Not c; y]); c; y], [], []);
                  (resi1, ResoAST, [lhs; c; Not (Imp [Not c; y])], [iteni1; imppi1], []);
                  (iteni2, Iten2AST, [lhs; Not c; Not x], [], []);
                  (imppi2, ImppAST, [Not (Imp [c; x]); Not c; x], [], []);
                  (resi2, ResoAST, [lhs; Not c; Not (Imp [c; x])], [iteni2; imppi2], []);
                  (andpi1, AndpAST, [Not rhs; Imp [c; x]], [], ["0"]);
                  (andpi2, AndpAST, [Not rhs; Imp [Not c; y]], [], ["1"]);
                  (generate_id (), ResoAST, [rhs], [resi1; resi2; andpi1; andpi2; b2ai], [])] in 
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* forall x_1, ..., x_n. F <-> ~ exists x_1, ..., x_n. ~F *)
       | [Eq (Forall _, _)] -> raise (Debug ("| process_simplify: forall case of connective_def at id "^i^" not supported |"))
       | [Eq _] -> raise (Debug ("| process_simplify: unexpected form of equivalence for connective_def at id "^i^" |"))
       | _ -> raise (Debug ("| process_simplify: expecting connective_def to derive a singleton equivalence at id "^i^" |")))
  (* t1 = t2 <-> x *)
  | (i, EqualsimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
       (* t = t <-> T *)
       | [Eq ((Eq (t, t') as lhs), (True as rhs))] when t = t' ->
       (*
          LTR:
          ---true
           T   
       *)
         let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
         let c' = try process_cl cl with
                  | Form.NotWellTyped frm -> raise (Debug ("| process_simplify: formula "^
                       (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
                  | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
         let is_frm =
         (match c' with
          | l :: _ ->
             (try (match Form.pform l with
                   | Fapp (Fiff, args) -> is_iff (Array.get args 0)
                   | _ -> raise (Debug ("| process_simplify: expecting head of clause to be an iff at id "^i^" |"))) with
              | Form.NotWellTyped frm -> raise (Debug ("| process_cong: formula "^(Form.pform_to_string frm)^" is not well-typed at id "^i^" |")))
          | _ -> raise (Debug ("| process_simplify: expecting clause for eq_simplify to be a singleton at id "^i^" |"))) in
         let b2a =
            (* equality over terms *)
            (if is_frm then
              (* equality over formulas:
                RTL:
                ---------eqn1  ---------eqn2
                x = x, ~x       x = x, x
                ------------------------res
                           x = x
              *)
              let eqn1i = generate_id () in
              let eqn2i = generate_id () in
              [(eqn1i, Equn1AST, [lhs; Not t], [], []);
               (eqn2i, Equn2AST, [lhs; t], [], []);
               (i, ResoAST, [lhs], [eqn1i; eqn2i], [])]
            else
              (* equality over terms:
                RTL:
                -----refl
                x = x
              *)
              [(generate_id (), EqreAST, [lhs], [], [])]) in
         process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
       (* t1 = t2 <-> F, when t1, t2 are different numeric constants *)
       | [Eq ((Eq (Int t1, Int t2) as lhs), (False as rhs))] when t1 <> t2 ->
       (* 
          LTR:
          -------asmp   ----------la_generic
          t1 = t2       ~(t1 = t2)
          ------------------------res
                    []
               -----------weaken
                    F
       *)
         let a2bi = generate_id () in
         let lagei = generate_id () in
         let resi = generate_id () in
         let a2b = [(lagei, LageAST, [Not lhs], [], []);
                    (resi, ResoAST, [], [a2bi; lagei], []);
                    (generate_id (), WeakenAST, [rhs], [resi], [])] in
       (*
           RTL:
           ---asmp  ----false
            F        ~F
            -----------res
                []
            ----------weaken
             t1 = t2
       *)
        let b2ai = generate_id () in
        let fi = generate_id () in
        let resi = generate_id () in
        let b2a = [(fi, FalsAST, [Not False], [], []);
                   (resi, ResoAST, [], [b2ai; fi], []);
                   (generate_id (), WeakenAST, [lhs], [resi], [])] in
        process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* ~(t = t) <-> F, if t is a numeric constant *)
       | [Eq ((Not (Eq (Int t, Int t')) as lhs), (False as rhs))] when t = t' ->
      (*
          LTR:
          --------asmp  ------la_generic
          ~(t = t)      t = t
          -------------------res
                   []
              ------------weaken
                   F
      *)
       let a2bi = generate_id () in
       let lagei = generate_id () in
       let resi = generate_id () in
       let a2b = [(lagei, LageAST, [Eq (Int t, Int t)], [], []);
                  (resi, ResoAST, [], [a2bi; lagei], []);
                  (generate_id (), WeakenAST, [rhs], [resi], [])] in
      (*
         RTL:
         ---asmp  ----false
          F        ~F
          -----------res
               []
          ----------weaken
             t = t
      *)
       let b2ai = generate_id () in
       let fi = generate_id () in
       let resi = generate_id () in
       let b2a = [(fi, FalsAST, [Not False], [], []);
                  (resi, ResoAST, [], [b2ai; fi], []);
                  (generate_id (), WeakenAST, [lhs], [resi], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       (* F = T <-> F *)
       (* TODO: This is here for one of the rules resulting from cvc5's eval hack, we need to remove this and 
          use elaboration by verit2016 to get rid of evals in the future *)
       | [Eq ((Eq (False, True) as lhs), (False as rhs))] ->
        (* 
           LTR:
           -----asmp   ---------------eqp1  --F  --T
           F = T       ~(F = T), F, ~T      ~F   T
           ----------------------------------------res
                              []
                         -----------weaken
                              F
        *)
          let a2bi = generate_id () in
          let eqp1i = generate_id () in
          let fi = generate_id () in
          let ti = generate_id () in
          let resi = generate_id () in
          let a2b = [(eqp1i, Equp1AST, [Not lhs; False; Not True], [], []);
                     (fi, FalsAST, [Not False], [], []);
                     (ti, TrueAST, [True], [], []);
                     (resi, ResoAST, [], [a2bi; eqp1i; fi; ti], []);
                     (generate_id (), WeakenAST, [rhs], [resi], [])] in
        (*
           RTL:
           ---asmp  ----false
            F        ~F
            -----------res
                []
            ----------weaken
               F = T
       *)
       let b2ai = generate_id () in
       let fi = generate_id () in
       let resi = generate_id () in
       let b2a = [(fi, FalsAST, [Not False], [], []);
                  (resi, ResoAST, [], [b2ai; fi], []);
                  (generate_id (), WeakenAST, [lhs], [resi], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
       | _ -> raise (Debug ("| process_simplify: expecting argument of eq_simplify to be an equivalence at id "^i^" |"))
      )
  (* aci_simp: x <-> y, where x and y are equivalent modulo associativity, commutativity,
     and idempotancy and have an identity element.
     - applies to all ACI, AC, or A operators 
       (and, or, bvor, bvand, bvadd, bvmul, concat, binary -, +, * ) *)
  
  | (i, AcisimpAST, cl, p, a) :: tl ->
      (match (get_expr_cl cl) with
      | [Eq (x, y)] ->
        let a2bi = generate_id () in
        let b2ai = generate_id () in
        let a2b = generate_acisimp_subproof a2bi x y in
        let b2a = generate_acisimp_subproof b2ai y x in
        (*let a2b = [(generate_id (), AcisimpAST, [y], [a2bi], [])] in
        let b2a = [(generate_id (), AcisimpAST, [x], [b2ai], [])] in*)
         process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai x y a2b b2a) acc) tl
      | _ -> raise (Debug ("| process_simplify: expecting argument of ac_simp to be an equivalence at id "^i^" |"))
      )
  (* all_simplify represents rewrite rules from cvc5. We assume that these come 
     from a version that uses the DSL which will specify cvc5 rewrites in terms
     of veriT rewrites (the rest of the simp rules) as specified by the arg of the
     rule, which we need to pattern-match on *)
  | (i, AllsimpAST, cl, p, a) :: tl ->
   (match a with
    | a1 :: _ when (compare_sub (String.trim a1) "and_simplify") -> process_simplify_aux acc ((i, AndsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "or_simplify") -> process_simplify_aux acc ((i, OrsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "not_simplify") -> process_simplify_aux acc ((i, NotsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "implies_simplify") -> process_simplify_aux acc ((i, ImpsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "equiv_simplify") -> process_simplify_aux acc ((i, EqsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "bool_simplify") -> process_simplify_aux acc ((i, BoolsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "connective_def") -> process_simplify_aux acc ((i, ConndefAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "eq_simplify") -> process_simplify_aux acc ((i, EqualsimpAST, cl, p, []) :: tl)
    | a1 :: _ when (compare_sub (String.trim a1) "ite_simplify") -> process_simplify_aux acc ((i, ItesimpAST, cl, p, []) :: tl)
    | a1 :: _ -> raise (Debug ("| process_simplify: DSL failure! Expecting arg of all_simplify step to have a rewrite rule via DSL at id "^i^", instead I have "^a1^" |"))
    | [] -> 
      match cl with
      (* (x = y) = (y = x) *)
      | [Eq ((Eq (x, y) as xy), (Eq (a, b) as yx)) as eq] when x = b && y = a ->
        (* To differentiate between the eqauls and iff case, we need to process
           the clause because we treat equality and iff as the same at the AST level *)
          let c' = try process_cl cl with
                   | Form.NotWellTyped frm -> raise (Debug ("| process_simplify: formula "^
                      (Form.pform_to_string frm)^" is not well-typed at id "^i^" |"))
                   | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "^i^" |"^s)) in
          (match c' with
           | l :: _ ->
             (* Are x and y (non-bool) terms or (bool) formulas? *)
             let is_frm = try (
                match Form.pform l with
                | Fapp (Fiff, args) -> (match Form.pform (Array.get args 0), Form.pform (Array.get args 1) with
                                        | Fapp (Fiff, args0), Fapp (Fiff, args1) -> 
                                            is_form (Array.get args0 0) && is_form (Array.get args0 1)
                                        | _, _ -> false)
                | _ -> false
              ) with
              | Form.NotWellTyped frm -> raise (Debug ("| process_simplify: formula "^
                 (Form.pform_to_string frm)^" is not well-typed at id "^i^" |")) in
              if is_frm then
                (*
                    ------------eqn2  ---------------eqp1
                    x = y, x, y       ~(y = x), y, ~x
                    ---------------------------------res
                            x = y, ~(y = x), y --(1)

                    -------------eqn1  ---------------eqp2  ------------------(1)  --------------------------------eqn2
                    x = y, ~x, ~y      ~(y = x), ~y, x      x = y, ~(y = x), y     (x = y) = (y = x), x = y, y = x
                    ----------------------------------------------------------------------------------------------res
                                                        (x = y) = (y = x), x = y --(2)

                    -------------------------------------eqn1  ------------------------(2)
                    (x = y) = (y = x), ~(x = y), ~(y = x)      (x = y) = (y = x), x = y
                    -------------------------------------------------------------------res
                                        (x = y) = (y = x), ~(y = x) --(3)

                    -------------eqn1  ---------------eqp2  ---------------------------(3)  ------------------------(2)
                    y = x, ~y, ~x      ~(x = y), ~x, y      (x = y) = (y = x), ~(y = x)     (x = y) = (y = x), x = y
                    ------------------------------------------------------------------------------------------------res
                                                        (x = y) = (y = x), ~x --(4)

                    ---------------eqp1 ---------------------(4)  ------------------------(2)
                    ~(x = y), x, ~y     (x = y) = (y = x), ~x     (x = y) = (y = x), x = y
                    ----------------------------------------------------------------------res
                                            (x = y) = (y = x), ~y --(5)

                    ------------eqn2  ---------------------(4)  ---------------------------(3)  ---------------------(5)
                    y = x, y, x       (x = y) = (y = x), ~x     (x = y) = (y = x), ~(y = x)     (x = y) = (y = x), ~y
                    -------------------------------------------------------------------------------------------------res
                                                            (x = y) = (y = x)   
                *)
                let eqn2i = generate_id () in
                let eqp1i = generate_id () in
                let resi1 = generate_id () in
                let eqn1i = generate_id () in
                let eqp2i = generate_id () in
                let eqn2i2 = generate_id () in
                let resi2 = generate_id () in
                let eqn1i2 = generate_id () in
                let resi3 = generate_id () in
                let eqn1i3 = generate_id () in
                let eqp2i2 = generate_id () in
                let resi4 = generate_id () in
                let eqp1i2 = generate_id () in
                let resi5 = generate_id () in
                let eqn2i3 = generate_id () in
                process_simplify_aux (List.rev_append
                  [(eqn2i, Equn2AST, [xy; x; y], [], []);
                   (eqp1i, Equp1AST, [Not yx; y; Not x], [], []);
                   (resi1, ResoAST, [xy; Not yx; y], [eqn2i; eqp1i], []);
                   (eqn1i, Equn1AST, [xy; Not x; Not y], [], []);
                   (eqp2i, Equp2AST, [Not yx; Not y; x], [], []);
                   (eqn2i2, Equn2AST, [eq; xy; yx], [], []);
                   (resi2, ResoAST, [eq; xy], [eqn1i; eqp2i; resi1; eqn2i2], []);
                   (eqn1i2, Equn1AST, [eq; Not xy; Not yx], [], []);
                   (resi3, ResoAST, [eq; Not yx], [eqn1i2; resi2], []);
                   (eqn1i3, Equn1AST, [yx; Not y; Not x], [], []);
                   (eqp2i2, Equp2AST, [Not xy; Not x; y], [], []);
                   (resi4, ResoAST, [eq; Not x], [eqn1i3; eqp2i2; resi3; resi2], []);
                   (eqp1i2, Equp1AST, [Not xy; x; Not y], [], []);
                   (resi5, ResoAST, [eq; Not y], [eqp1i2; resi4; resi2], []);
                   (eqn2i3, Equn2AST, [yx; y; x], [], []);
                   (i, ResoAST, [eq], [eqn2i3; resi4; resi3; resi5], [])] acc) tl
              else
                (* 
                    -------------------------eqn1  -------------------------eqn2
                    (x = y) = (y = x), x != y      (x = y) = (y = x), x = y
                    -------------------------------------------------------res
                                      (x = y) = (y = x)
                *)
                (* We can't use this solution for the formula case (where x, y are Bool) because of a subtlety of SMTCoq: 
                   it treats x = y and y = x as the same only for equalities but not for equivalences; so in the previous case
                   eqn2 would necessarily generate (x = y) = (y = x), x = y, y = x *)
                let eqn1i = generate_id () in
                let eqn2i = generate_id () in
                process_simplify_aux (List.rev_append
                  [(eqn1i, Equn1AST, [eq; Not xy], [], []);
                   (eqn2i, Equn2AST, [eq; xy], [], []);
                   (i, ResoAST, [eq], [eqn1i; eqn2i], [])] acc) tl
           | _ -> raise (Debug ("| process_simplify: expecting clause to have one literal at id "^i^" |")))
      (*| [Eq ((x as lhs), (False as rhs))] ->
      (*
          LTR:
          --------asmp  ------la_generic
              x           ~x
          -------------------res
                   []
              ------------weaken
                   F
      *)
       let a2bi = generate_id () in
       let lagei = generate_id () in
       let resi = generate_id () in
       let a2b = [(lagei, LageAST, [Not x], [], []);
                  (resi, ResoAST, [], [a2bi; lagei], []);
                  (generate_id (), WeakenAST, [rhs], [resi], [])] in
     (*
        RTL:
        ---asmp  ----false
         F        ~F
         -----------res
              []
         ----------weaken
              x
     *)
       let b2ai = generate_id () in
       let fi = generate_id () in
       let resi = generate_id () in
       let b2a = [(fi, FalsAST, [Not False], [], []);
                  (resi, ResoAST, [], [b2ai; fi], []);
                  (generate_id (), WeakenAST, [lhs], [resi], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
      | [Eq ((x as lhs), (True as rhs))] ->
      (*
          LTR:
          ---true
           T   
      *)
       let a2b = [(generate_id (), TrueAST, [rhs], [], [])] in
      (*
          RTL:
          ---la_generic
           x   
      *)
       let b2a = [(generate_id (), LageAST, [lhs], [], [])] in
       process_simplify_aux (List.rev_append (simplify_to_subproof i (generate_id ()) (generate_id ()) lhs rhs a2b b2a) acc) tl
      (* Assuming that we catch all rewrites except generic LIA rewrites, for which we use this catch-all LIA rule *)
      | _ -> process_simplify_aux (((i, LiaRewriteAST, cl, p, a)) :: acc) tl)*)
      | _ -> process_simplify_aux (((i, HoleAST, cl, p, a)) :: acc) tl)
  | (i, RarerewriteAST, cl, p, a) :: tl -> process_simplify_aux (((i, HoleAST, cl, p, a)) :: acc) tl
  | (i, SubproofAST subcl, cl, p, a) :: tl -> let subcl' = process_simplify_aux [] subcl in
    process_simplify_aux (((i, SubproofAST subcl', cl, p, a)) :: acc) tl
  | h :: tl -> process_simplify_aux ((h) :: acc) tl
  | [] -> List.rev acc
  in process_simplify_aux [] c


(* => Transformation Step: Process holes in proof; cvc5 produces holes with arg ARITH_POLY_NORM which
      are LIA tautologies that can be sent to Micromega *)
let rec process_hole (c : certif) : certif =
  let rec aux (acc : certif) (c : certif) : certif =
    match c with
    | (i, HoleAST, cl, p, a) :: tl when
        (if (List.length a > 0) then
          (compare_sub (String.trim (List.hd a)) "ARITH_POLY_NORM")
        else false) -> aux ((i, ArithpolynormAST, cl, p, a) :: acc) tl
    | (i, SubproofAST subcl, cl, p, a) :: t ->
        aux ((i, SubproofAST (process_hole subcl), cl, p, a) :: acc) t
    | h :: tl -> aux (h :: acc) tl
    | [] -> List.rev acc
  in aux [] c


(* => Transformation Step: Remove trivial clauses that prove `C, x, ~x` for any `C` and `x` since these clauses     
      cause the checker to fail *)
(* Transformation (similar for `t2: C2, ~x`):
   t1: C1, x, ~x                                            ...
       ...                                              t2: C2, x                                      
   t2: C2, x                                     -->        ...
       ...                                              t3a: C1, C2, x       by Weaken [t2]
   t3: C3, x        by Resolution [L t1 M t2 N]         t3: C3, x            by Resolution [L t3a M t2 N]
*)
(* Find the IDs of all resolution steps in c that use i as a premise *)
let find_res (c : certif) (i : id) : id list =
  let rec find_res_aux (c : certif) (i : id) (ids : id list) : id list =
    match c with
    | (i', r, _, p, _) :: tl when (r = ResoAST || r = ThresoAST) && List.exists ((=) i) p -> 
        find_res_aux tl i (i' :: ids)
    | _ :: tl -> find_res_aux tl i ids
    | [] -> ids
  in find_res_aux c i []

(* From cl, find terms x and y such that they are negations of each other; 
   return (x, y, cl without x and y) 
   Exception: we won't handle tautology rules since they can't be eliminated 
   completely from the cerficate *)
let find_triv_lits (cl : clause) : (term * term * clause) =
  let rec find_triv_lits_aux (cl : clause) : (term * term) =
    match cl with
    | h :: tl -> (match List.find_opt (fun x -> neg_mod_dneg_symm h x) tl with
                  | Some y -> (h, y)
                  | None -> find_triv_lits_aux tl)
    | [] -> raise (Debug ("| find_triv_lits_aux: clause doesn't have trivial literals (x and ~x for some x) |"))
  in
  let (l1, l2) = find_triv_lits_aux cl in
  (l1, l2, remove l1 (remove l2 cl))

let process_trivial (c : certif) : certif =
  let cog_cl_tbl : (id, clause) Hashtbl.t = Hashtbl.create 100003 in
  let rec populate_cog_tbl (cert : certif) : unit =
    List.iter (fun (i, r, cl, _, _) ->
      (match r with
       | SubproofAST subcl -> populate_cog_tbl subcl
       | _ -> ());
      Hashtbl.replace cog_cl_tbl i cl) cert
  in populate_cog_tbl c;
  (* Used instead of get_cl in replace_res below to avoid repeated linear scans over the whole
     original certificate every time `replace_res` needs a premise's clause *)
  let get_cl_cog (i : id) : clause option = Hashtbl.find_opt cog_cl_tbl i in
  (* Check if certificate contains a `tautology` step (TautAST) 
     that derives from `t1` *)
  let used_as_taut_premise (t1 : id) (tl : certif) : bool =
    List.exists (fun (_, r, _, p, _) -> r = TautAST && List.mem t1 p) tl in
  (* Extends used_as_taut_premise transitively through single-premise Reso/Threso "alias" steps *)
  let rec taut_protected (t1 : id) (tl : certif) : bool =
    used_as_taut_premise t1 tl ||
    List.exists (fun (i, r, _, p, _) -> (r = ResoAST || r = ThresoAST) && p = [t1] && taut_protected i tl) tl in
  (* Whether id `p`'s own, original clause is trivial and will actually be eliminated by
     process_trivial - checked against the whole, original certificate. 
     Used by replace_res below to keep it from
     picking a "partner" clause that is itself about to be eliminated:
                    ----------t2
       p, ~p         q, ~q, ~p 
       -----------------------------res
                  i : q, ~q
     If t2 is picked as the partner for eliminating `p, ~p`, the new step built to replace `i`
     ends up citing t2 directly. But t2 is trivial too, and gets dropped by its own, separate
     elimination - leaving the new step pointing at an id that no longer exists. *)
  let cog_is_trivial (p : id) : bool =
    match get_cl_cog p with
    | Some cl -> (List.exists (fun x -> List.exists (fun y -> neg_mod_dneg_symm y x) cl) cl)
                 && not (taut_protected p c)
    | None -> false in
  let rec process_trivial_aux (acc : certif) (c : certif) (cog : certif) (weakened_ids : id list) : certif =
    match c with
    (* Match if c1 is trivial *)
    | (t1, r1, c1, p1, a1) :: tl when (List.exists (fun x -> (List.exists (fun y -> neg_mod_dneg_symm y x) c1)) c1)
                                    && not (taut_protected t1 tl) ->
        let x, notx, _ = try find_triv_lits c1 with
                         | Debug s -> raise (Debug ("| process_trivial_aux: at id "^t1^" |"^s)) in
        let ids = find_res tl t1 in (* IDs of all resolutions that use t1 as a premise, ie, all t3s *)
        (* For each t3 compute replacement [t3a; new_t3]; if t3 generates yet another trivial clause,
           premises and residual clause must be carried over;
           t1i is the ID of the corresponding step with the trivial clause t1;
           res is the residual clause and pids the residual premise IDs that must be added to t3 in case of recursive trivial clause *)
        (* replace_res uses cog from process_trivial_aux (a stable snapshot of the certif from before any
           trivial-clause elimination, safe to share across recursive calls); c1, x, notx are the *pivot*
           clause and literals of whichever trivial clause is currently being eliminated, and must be passed
           in explicitly (not closed over) since the recursive case below eliminates a *different* trivial
           clause (t3, with its own pivot) using this same function *)
        let replace_res (c1 : clause) (x : term) (notx : term) (t1i : id) (t3: id) (res : clause) (pids : id list) : certif =
          match get_step t3 tl with
          | Some ((t3, r3, c3, p3, a3) as s) ->
              (* Find t2 from p3, the first id (that isn't t1, and won't itself be eliminated as
                 trivial - see cog_is_trivial's own comment) whose clause c2 has either x or ~x *)
              (match (List.find_opt (fun p -> if p = t1i || cog_is_trivial p then false else match get_cl_cog p with
                                             | Some c2 -> (List.exists (eq_mod_dneg_symm x) c2) || (List.exists (eq_mod_dneg_symm notx) c2)
                                             | None -> false (* If we did the following, this exception would be raised when some resolution `t2` has premises
                                                                p and q both of which are trivial:
                                                                raise (Debug ("| process_trivial_aux.replace_res: from id "^t3
                                                                ^" can't fetch clause at premise "^p^" |"))*)) p3) with
              | Some pi ->
                 let t2 = pi in
                 let c2 = match (get_cl_cog t2) with
                          | Some c2' -> c2'
                          | None -> raise (Debug ("| process_trivial_aux.replace_res: from id "^t3
                                          ^" can't fetch clause at premise "^t2^" |")) in
                 let t3a = generate_id () in
                 let c3a = (remove notx (remove x c1)) @ c2 in (* C1, C2, x *)
                 let p3new = (remove t2 (replace t1i t3a p3)) @ pids in
                 (* SMTCoq implicitly removes duplicates except when they are derived by Weaken, so we
                    need to explicitly remove duplicates here in case `res @ c3a` has any *)
                 [(t3a, WeakenAST, to_uniq_mod_dneg_symm (res @ c3a), [t2], []);
                  (t3, ResoAST, c3, p3new, [])]
              | None -> (*Printf.printf ("Weakening step to itself:\n%s\n") (string_of_step s);*)
                [s] (* Trivial clause is being resolved to generate another trivial clause *))
          | None -> raise (Debug ("| process_trivial_aux.replace_res: can't find step from id "^t3^" while removing trivial clause at id "^t1i^" |")) in
        (* Go through `tl` and replace all derivations of any id from `ids`, with `replace_res(id)`,
           where `ids` are IDs of all resolution steps that use `i` - the current step - as a premise;
           `stack` is a tuple `(acc, c1, x, notx, t1i, ids, res, pids)` where
            - `c1`, `x`, `notx` are the pivot clause and literals of the trivial clause currently 
              being eliminated (`t1`'s own, or - in the recursive "trivial produces trivial" case - `t3`'s own);
            - `t1i` is the ID of the corresponding step with the trivial clause `t1`;
            - `res` is the residual clause and `pids` the residual premise IDs that must 
               be added to `t3` in case of recursive trivial clause;
           `weakened_ids` stores the IDs of clauses that have already been processed by 
           process_trivial so that when an ID is reached via multiple paths, it is processed 
           only once *)
        (* `ids` is the fixed (never-growing) set of step ids we're looking for at this
           elimination level; once every one of them has been found and passed, we return
           it untouched. *)
        (* Returns `None` if the elimination can't be carried out soundly;
           causes `process_trivial` to give up on eliminating this clause 
           entirely*)
        let rec process_tl_iter (tl : certif) (weakened_ids : id list)
            (stack : (certif * clause * term * term * id * id list * clause * id list) list)
            : (certif * id list) option =
          match stack with
          | [] -> Some (tl, weakened_ids)
          | (acc, c1, x, notx, t1i, ids, res, pids) :: rest_stack ->
            if ids = [] || tl = [] then
              (* Current (innermost) task is done: splice its accumulated prefix onto whatever of
                 the certificate remains untouched, and resume whichever task was paused below it
                 (if any) from exactly that point - matching process_tl's old `ids = []`/`tl = []`
                 return, now just handed to the next stack frame instead of a caller. *)
              let spliced = List.rev_append acc tl in
              (match rest_stack with
               | [] -> Some (spliced, weakened_ids)
               | _ -> process_tl_iter spliced weakened_ids rest_stack)
            else
              (match tl with
               | (i, r, c, p, a) :: t ->
                   let ids_rem = remove i ids in
                   (* If a step was already replaced before through another path down the proof, don't do it again. *)
                   if (not (List.exists ((=) i) weakened_ids)) && (List.exists ((=) i) ids) then
                     let weakened_ids' = i :: weakened_ids in
                     let replaced = replace_res c1 x notx t1i i res pids in
                     if List.length replaced = 1 then
                       (* i used the eliminated clause `p, ~p` but no other premise of i has p
                          or ~p to patch it with:

                            p, ~p           i's other premises (none with p or ~p)
                            -----------------------------------------------------res
                                                     i : y
                          We assume y must in turn contain some complementary pair q, ~q of its
                          own (since p/~p had nothing to cancel against, they should still be
                          sitting in y), and cascade the same elimination onto i:
                            q, ~q, z           i's own consumers...
                            ---------------------------------------res
                                          (whatever used i)
                          if y has no complementary pair, give up on eliminating clause. *)
                       (match replaced with
                        | [(t3, r3, c3, p3, a3)] ->
                            let ids' = find_res t t3 in
                            (match (try Some (find_triv_lits c3) with Debug _ -> None) with
                             | None -> None
                             | Some (x3, notx3, new_res) ->
                               let new_pids = [] in
                               process_tl_iter t weakened_ids'
                                 (([], c3, x3, notx3, t3, ids', new_res, new_pids) ::
                                  (acc, c1, x, notx, t1i, ids_rem, res, pids) :: rest_stack))
                        | _ -> raise (Debug ("| process_tl: replace_res returns a singleton list but matching a non-singleton case at id "^i^" |")))
                     else
                       process_tl_iter t weakened_ids'
                         ((List.rev_append replaced acc, c1, x, notx, t1i, ids_rem, res, pids) :: rest_stack)
                   else
                     process_tl_iter t weakened_ids
                       (((i, r, c, p, a) :: acc, c1, x, notx, t1i, ids_rem, res, pids) :: rest_stack)
               | [] -> Some (List.rev acc, weakened_ids) (* unreachable: guarded by tl = [] above *))
        in
        (match process_tl_iter tl weakened_ids [([], c1, x, notx, t1, ids, [], [])] with
         | Some (tl', weakened_ids') -> process_trivial_aux acc tl' cog []
         | None -> process_trivial_aux ((t1, r1, c1, p1, a1) :: acc) tl cog weakened_ids)
    | (i, SubproofAST subcl, cl, p, a) :: tl ->
        let subcl' = process_trivial_aux [] subcl cog weakened_ids in
        process_trivial_aux ((i, SubproofAST subcl', cl, p, a) :: acc) tl cog weakened_ids
    | st :: tl -> process_trivial_aux (st :: acc) tl cog weakened_ids
    | [] -> List.rev acc
  in process_trivial_aux [] c c []


(* => Transformation Step: Remove any steps that are unused. Doing this might make other 
  steps in the certificate unused. So this procedure must be applied to a fixpoint. *)

(* Is step i used in certificate c? *)
let step_used (i : id) (c : certif) : bool =
  List.exists (fun (_, _, _, ps, _) -> 
               List.exists (fun p -> p = i) ps) c

let rec process_unused (c : certif) : certif =
  (* aux removes all unused steps in c and returns a tuple containing
     1. the modified certif 
     2. a bool flag that is true if at least one step has been removed. *)
  let rec aux (acc : certif) (removed : bool) (c : certif) : certif * bool =
    match c with
    (* The last step is never subject to removal *)
    | h :: [] -> (List.rev (h :: acc), removed)
    | h :: tl ->
        let i = get_id h in
        if not (step_used i tl) then
          (* Remove h and set flag *)
          aux acc true tl
        else
          (* Keep h and carry the flag forward *)
          aux (h :: acc) removed tl
    | [] -> (List.rev acc, removed)
  in
  (* Keep applying process_unused until no steps are removed *)
  match (aux [] false c) with
  (* | c', _ -> c' *)
  | (c', true) -> process_unused c'
  | (c', false) -> c'


(* Final processing and linking of AST *)
(* Ordering constraint:
   1. process_proj before process_subproof because subproof turns all projection
      rules to tautological rules and needs them to have arguments for this. To remove
      constraint, search for projection within `extend_cl`.
   1b. hoist_nested_subproofs right before process_subproof (after everything that can
      introduce a SubproofAST nested inside another one, namely process_simplify's
      simplify_to_subproof - see the comment above hoist_nested_subproofs), so
      process_subproof never sees a SubproofAST whose own body still contains another one.
   2. process_same must come at the end because it removes clauses that the Coq checker will
      consider same, but the other transformations don't. For example, if clause c1 contains 
      duplicates, and c2 is c1 modulo duplicate removal, c2 is the "same" as c1 for the checker
      since it reasons modulo duplicate removal, but process_same would remove c2 and some c3 that
      points to c2 would now point to c1; other transformations here don't reason modulo 
      duplicate removal, so they would see the duplicate in c1, when they would be expecting
      to have the duplicates removed *)
let preprocess_certif (c: certif) : certif =
  (* Printf.printf ("Certif before preprocessing: \n%s\n") (string_of_certif c); *)
  try
  (let c1 = store_shared_terms c in
  let c2 = process_fins c1 in
  let c3 = process_hole c2 in
  let c4 = process_notnot c3 in
  let c4' = process_and_intro c4 in
  let c5 = process_same c4' in
  let c6 = process_cong c5 in
  let c7 = process_trans c6 in
  let c8 = process_simplify c7 in
  let c9 = process_proj c8 in
  let c9' = hoist_nested_subproofs c9 in
  let c10 = process_subproof c9' in
  let c11 = process_trivial c10 in
  let c12 = process_unused c11 in
  c12) with
  | Debug s -> raise (Debug ("| VeritAst.preprocess_certif: failed to preprocess |"^s))

let process_certif (c : certif) : VeritSyntax.id list =
  (* Tail-recursive and split into two passes: 
     1. mk_clause runs left-to-right, in original certificate order; 
     2. each step is linked to its immediate successor *)
  let rec build (acc : VeritSyntax.id list) (c : certif) : VeritSyntax.id list =
    match c with
    | (i, r, cl, p, a) :: t ->
        let i' = VeritSyntax.id_of_string i in
        let r' = try process_rule r with
                 | Debug s -> raise (Debug
                    ("| VeritAst.process_certif: can't process clause at id "
                    ^i^"|"^s)) in
        let cl' = try process_cl cl with
                 | Form.NotWellTyped p -> raise (Debug ("VeritAst.process_certif: formula "^
                              (Form.pform_to_string p)^" is not well-typed at id "^i))
                 | Debug s -> raise (Debug ("| VeritAst.process_certif: can't process clause at id "
                              ^i^" |"^s)) in
        let p' = List.map (VeritSyntax.id_of_string) p in
        let a' = List.map (VeritSyntax.id_of_string) a in
        let res = mk_clause (i', r', cl', p', a') in
        build (res :: acc) t
    | [] -> acc
  in
  let results_rev = build [] c in
  (* results_rev is in reverse (last step first); for consecutive `x :: y :: _`, `y` immediately
     precedes `x` in original order, so link `y` (earlier) to `x` (later). *)
  let rec link_pairs (l : VeritSyntax.id list) : unit =
    match l with
    | x :: (y :: _ as rest) ->
        (try SmtTrace.link (get_clause y) (get_clause x) with
        | Debug s -> raise (Debug ("| VeritAst.process_certif: linking clauses |"^s)));
        link_pairs rest
    | _ -> ()
  in
  link_pairs results_rev;
  List.rev results_rev
