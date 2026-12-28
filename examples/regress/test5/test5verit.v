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

Section Test5.
     Verit_Checker "test5.smt2" "test5.veritpf".
End Test5.

(*Lemma ex5: forall p, p || (negb p).
Proof.
  verit_bool.
Qed.*)
