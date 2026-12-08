Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "andsingle_combined.smt2" "andsingle_combined.pf".
End ACISimp.
