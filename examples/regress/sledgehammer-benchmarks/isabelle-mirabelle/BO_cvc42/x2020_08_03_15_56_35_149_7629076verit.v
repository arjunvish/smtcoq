From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test9.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_15_56_35_149_7629076verit.v". Abort.
  Verit_Checker "x2020_08_03_15_56_35_149_7629076.smt_in" "x2020_08_03_15_56_35_149_7629076.smt_inproofnew".
End test9.

