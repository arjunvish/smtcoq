Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "oror_idem.smt2" "oror_idem.pf".
End ACISimp.
