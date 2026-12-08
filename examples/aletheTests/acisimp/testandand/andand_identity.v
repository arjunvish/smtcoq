Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "andand_identity.smt2" "andand_identity.pf".
End ACISimp.
