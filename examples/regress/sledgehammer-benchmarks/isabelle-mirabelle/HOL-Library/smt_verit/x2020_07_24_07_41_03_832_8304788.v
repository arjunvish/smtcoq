From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test30.
  Goal True. idtac "". idtac "isabelle-mirabelle/HOL-Library/smt_verit/x2020_07_24_07_41_03_832_8304788.v". Abort.
  Verit_Checker "x2020_07_24_07_41_03_832_8304788.smt_in" "x2020_07_24_07_41_03_832_8304788.smt_inproofnew".
End test30.
