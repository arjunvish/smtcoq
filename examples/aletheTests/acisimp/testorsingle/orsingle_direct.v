Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "orsingle_direct.smt2" "orsingle_direct.pf".
End ACISimp.
