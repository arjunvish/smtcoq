From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test14.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_15_23_28_446_6397402verit.v". Abort.
  Verit_Checker "x2020_08_03_15_23_28_446_6397402.smt_in" "x2020_08_03_15_23_28_446_6397402.smt_inproofnew".
End test14.

