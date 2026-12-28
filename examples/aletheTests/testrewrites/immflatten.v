(**************************************************************************)
(*                                                                        *)
(*     SMTCoq                                                             *)
(*     Copyright (C) 2011 - 2021                                          *)
(*                                                                        *)
(*     See file "AUTHORS" for the list of authors                         *)
(*                                                                        *)
(*   This file is distributed under the terms of the CeCILL-C licence     *)
(*                                                                        *)
(**************************************************************************)


(* [From SMTCoq Require Import SMTCoq.] loads the SMTCoq library.
   If you are using native-coq instead of Coq 8.9, replace it with:
     Require Import SMTCoq.
   *)
   From SMTCoq Require Import SMTCoq.
   From Stdlib Require Import Bool.
   
   From Stdlib Require Import ZArith.
   From Stdlib Require Import Uint63.
   
   (*Local Open Scope uint63_scope.*)
   Local Open Scope uint63_scope.
   Local Open Scope array_scope.
   Local Open Scope uint63_scope.
   
   Section Acsimp1.
     Verit_Checker "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/smt/immflatten.smt2" "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/proof/immflatten.pf".
   End Acsimp1.

   Section Acsimp2.
     Verit_Checker "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/smt/immflatten2.smt2" "/home/arjun/Desktop/smtcoq/arjunvish-smtcoq-veritAst/smtcoq/examples/aletheTests/testrewrites/proof/immflatten2.pf".
   End Acsimp2.