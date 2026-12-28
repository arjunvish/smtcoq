From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test30.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_16_51_48_838_5354134verit.v". Abort.
  Verit_Checker "x2020_08_03_16_51_48_838_5354134.smt_in" "x2020_08_03_16_51_48_838_5354134.smt_inproofnew".
End test30.

