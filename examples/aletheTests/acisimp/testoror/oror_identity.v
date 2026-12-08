Add Rec LoadPath "../../../../src" as SMTCoq.

Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section ACISimp.
  Verit_Checker "oror_identity.smt2" "oror_identity.pf".
End ACISimp.
