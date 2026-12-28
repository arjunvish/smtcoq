From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.
Section Benchmark.
  Verit_Checker "ex1.smt2" "ex1wrong.pf".
End Benchmark.