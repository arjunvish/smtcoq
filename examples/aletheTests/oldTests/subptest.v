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


(* [From SMTCoq Require Import SMTCoq.] loads the SMTCoq library.
   If you are using native-coq instead of Coq 8.9, replace it with:
     Require Import SMTCoq.
   *)
From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.

From Stdlib Require Import ZArith.
From Stdlib Require Import Uint63.

Import BVList.BITVECTOR_LIST.
Local Open Scope bv_scope.

Import FArray.
Local Open Scope farray_scope.

(* Examples that check ZChaff certificates *)

(*Local Open Scope uint63_scope.*)
Local Open Scope uint63_scope.
Local Open Scope array_scope.
Local Open Scope uint63_scope.
Section Subproof.
  Verit_Checker "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/oldTests/subproof.smt2" "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/oldTests/subproof.pf".
End Subproof.

(*Section Subproof2.
  Verit_Checker "../examples/aletheTests/oldTests/subproof2.smt2" "../examples/aletheTests/oldTests/subproof2.pf".
End Subproof2.*)