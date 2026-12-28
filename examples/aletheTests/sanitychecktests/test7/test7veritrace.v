From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.

From Stdlib Require Import ZArith.
From Stdlib Require Import Uint63.

Local Open Scope uint63_scope.

Section Test7Trace.
     Verit_Checker_Trace "test7.smt2" "test7verit.pf".
End Test7Trace.
