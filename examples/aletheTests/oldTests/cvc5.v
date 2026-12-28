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

Lemma ex1: negb (true && (negb true)).
Proof.
  cvc5_bool.
Qed.

Lemma ex2: true || false.
Proof.
  cvc5_bool.
Qed.

Lemma ex3: forall p, negb (p && (negb p)).
Proof.
  cvc5_bool.
Qed.

Lemma ex4: forall a b c, ((a || b || c) && ((negb a) || (negb b) || (negb c)) && ((negb a) || b) && ((negb b) || c) && ((negb c) || a)) = false.
Proof.
  cvc5_bool.
Qed.

Lemma ex5: forall p, p || (negb p).
Proof.
  cvc5_bool.
Qed.


Local Open Scope Z_scope.

(* Subproofs
Lemma ex6: forall (a b : Z) (P : Z -> bool) (f : Z -> Z),
  (negb (Z.eqb (f a) b)) || (negb (P (f a))) || (P b).
Proof.
  cvc5_bool.
Qed.*)

Lemma ex7: forall
    (x y: Z)
    (f: Z -> Z),
    x = y + 1 -> f y = f (x - 1).
Proof.
  cvc5_bool.
Qed.