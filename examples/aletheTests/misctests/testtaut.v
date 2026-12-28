From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.
   
From Stdlib Require Import ZArith.
From Stdlib Require Import Uint63.
   
Section Test.
  Verit_Checker "testtaut.smt2" "testtaut.pf".
End Test.