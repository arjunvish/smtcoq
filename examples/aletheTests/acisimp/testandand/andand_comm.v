Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "andand_comm.smt2" "andand_comm.pf".
End ACISimp.
