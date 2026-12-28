From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test39.
  Goal True. idtac "". idtac "isabelle-mirabelle/HOL-Library/smt_verit/x2020_07_24_00_32_10_259_5099720.v". Abort.
  Verit_Checker "x2020_07_24_00_32_10_259_5099720.smt_in" "x2020_07_24_00_32_10_259_5099720.smt_inproofnew".
End test39.
