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

From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.

From Stdlib Require Import ZArith.
From Stdlib Require Import Uint63.

Local Open Scope uint63_scope.

Section Test6.
     Verit_Checker_Trace "test6.smt2" "test6.cvc5pf".
End Test6.

(*
Goal forall (a b : Z) (P : Z -> bool) (f : Z -> Z),
  (negb (Z.eqb (f a) b)) || (negb (P (f a))) || (P b).
Proof.
  verit_bool.
Qed.
*)