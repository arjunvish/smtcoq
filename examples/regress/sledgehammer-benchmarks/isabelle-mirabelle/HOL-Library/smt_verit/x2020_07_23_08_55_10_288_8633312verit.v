From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test58.
  Goal True. idtac "". idtac "isabelle-mirabelle/HOL-Library/smt_verit/x2020_07_23_08_55_10_288_8633312verit.v". Abort.
  Verit_Checker "x2020_07_23_08_55_10_288_8633312.smt_in" "x2020_07_23_08_55_10_288_8633312.smt_inproofnew".
End test58.

