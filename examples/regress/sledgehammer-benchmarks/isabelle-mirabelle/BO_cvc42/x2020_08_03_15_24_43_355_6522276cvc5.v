From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test6.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_15_24_43_355_6522276cvc5.v". Abort.
  Verit_Checker "x2020_08_03_15_24_43_355_6522276.smt_in" "x2020_08_03_15_24_43_355_6522276.cvc5oldpf".
End test6.

