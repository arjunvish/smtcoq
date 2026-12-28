From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test63.
  Goal True. idtac "". idtac "isabelle-mirabelle/HOL-Library/smt_verit/x2020_07_24_02_11_33_512_5107654.v". Abort.
  Verit_Checker "x2020_07_24_02_11_33_512_5107654.smt_in" "x2020_07_24_02_11_33_512_5107654.smt_inproofnew".
End test63.
