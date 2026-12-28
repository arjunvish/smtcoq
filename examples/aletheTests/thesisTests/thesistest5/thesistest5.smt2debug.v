From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool. 
From Stdlib Require Import Uint63. 
Local Open Scope uint63_scope.

Section thesistest5.smt2debug. 

 Parse_certif_verit t_i t_func t_atom t_form root used_roots trace 
 "./Thesis_Tests/thesistest5/thesistest5.smt2.smt2" 
 "./Thesis_Tests/thesistest5/thesistest5.smt2.pf". 

 Definition nclauses := Eval vm_compute in (match trace with Certif a _ _ => a end). (* Size of the state *)
 Print nclauses.
End thesistest5.smt2debug.