Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "orsingle_direct_dup.smt2" "orsingle_direct_dup.pf".
End ACISimp.
