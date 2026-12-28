From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.
Section Testboolsimp1Debug.
  Verit_Checker
    "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/smt/boolsimpsanity.smt2"
    "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/proof/boolsimpsanity.pf".
End Testboolsimp1Debug.
