From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test26.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_15_24_41_942_6515590cvc5.v". Abort.
  Verit_Checker "x2020_08_03_15_24_41_942_6515590.smt_in" "x2020_08_03_15_24_41_942_6515590.cvc5oldpf".
End test26.

