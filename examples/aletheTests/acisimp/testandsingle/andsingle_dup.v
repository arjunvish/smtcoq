Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "andsingle_dup.smt2" "andsingle_dup.pf".
End ACISimp.
