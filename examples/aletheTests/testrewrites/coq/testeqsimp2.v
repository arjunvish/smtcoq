From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool.
Section Testeqsimp2Debug.
  Verit_Checker
    "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/smt/eqsimp2.smt2"
    "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/proof/eqsimp2.pf".
End Testeqsimp2Debug.
