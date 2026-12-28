From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test16.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_17_08_43_615_6004000.v". Abort.
  Verit_Checker "x2020_08_03_17_08_43_615_6004000.smt_in" "x2020_08_03_17_08_43_615_6004000.smt_inproofnew".
End test16.
