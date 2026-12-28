From SMTCoq Require Import SMTCoq.
From Stdlib Require Import Bool. 
From Stdlib Require Import Uint63. 
Local Open Scope uint63_scope.

Section ex1debug. 

 Parse_certif_verit t_i1 t_func1 t_atom1 t_form1 root1 used_roots1 trace1 
 "ex1/ex1.smt2" 
 "ex1/ex1wrong.pf". 

 Definition nclauses1 := Eval vm_compute in (match trace1 with Certif a _ _ => a end). (* Size of the state *)
 Print nclauses1.
End ex1debug. 
