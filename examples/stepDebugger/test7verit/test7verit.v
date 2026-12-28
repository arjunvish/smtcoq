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

Section Test7.
     Verit_Checker "test7verit.smt2" "test7verit.pf".
End Test7.

(*
Variable P : Z -> bool.
Variable a : Z.
Goal (forall (x : Z), P x) -> P a.
Proof. verit. Qed.
*)