From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.


Section test21.
  Goal True. idtac "". idtac "isabelle-mirabelle/BO_cvc42/x2020_08_03_16_33_43_702_4662652.v". Abort.
  Verit_Checker "x2020_08_03_16_33_43_702_4662652.smt_in" "x2020_08_03_16_33_43_702_4662652.smt_inproofnew".
End test21.
