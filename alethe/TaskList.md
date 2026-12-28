# Alethe Task List

This branch of SMTCoq builds a checker for proofs in the Alethe proof format. This is done by
transforming Alethe proof certificates into certificates in SMTCoq's internal proof format. A lot of the development is done by supervising
Claude Code.

The checker is operational but incomplete. It works for a subset of the `QF_UF` logic. It has 
been tested on a set of benchmarks, reduced to the logic that it supports - 
see `/examples/thesis-exp` and [this](https://cs.union.edu/~viswanaa/thesis.pdf) thesis.

## Benchmark Completeness
- [x] **Make checker complete over thesis benchmarks.** For my thesis I used 138 benchmarks from 
a larger set of (around 4000) benchmarks to compare SMTCoq's alethe checker with its old checker.
It proved more benchmarks and generated less holes, but the new checker still fails (for cvc5) 
on 7 benchmarks. Goal: fix these. All 7 tests are in the `root/examples/aletheTests/thesisTests`
folder. The issue with all tests seem to be that the transformations are adding terms to the
clauses in the certificate such that the final value doesn't derive the empty clause.
- [x] **Make checker complete over all sanity check benchmarks.** There are 8 very simple "sanity 
check" benchmarks for which we expect the checker to work but the checker fails on 4 of these 
(4/16 because all 8 of them are tested over cvc5 and veriT proofs). The document at 
`root/examples/aletheTests/sanitycheckTests/Notes.md` explains these benchmark and its folder 
contains all the sanity check benchmarks.
- [ ] **Make checker complete over QF_UF benchmarks.** 
    + Previuosly we filtered the SMTLIB QF_UF benchmark set down to 4115 
    SMT files and checked each of them against the Alethe proofs produced 
    for them from cvc5 and veriT. That gave 8230 benchmarks to run the 
    checker over and the results weren't encouraging. The checker returned 
    `true` for 39, `false` for 13, times out for 710 and failed with some 
    sort of exception on 7466 files. The results are explained in the last 
    page [here](https://docs.google.com/document/d/1hMCaCjCyOfbsnFupOBUtsie-Ane5TCrdwjdbFnaCQzM/edit?usp=sharing).
    We need to bring this benchmark set to completion if we want to 
    publish this work. See `root/examples/aletheTests/QFUFTests/` for mroe 
    details. The output from Coq for each of these benchmarks is in the 
    `other_v.txt` file in this folder and the folder also contains a 
    representative test case for each problem class from the benchmark set;
    `otherSummary.md` explains each of these problem classes.
    + We are now working with an updated version of this experiment by 
    running the benchmarks locally using Claude Code. `~/CLAUDE.md` 
    contains Claude's reports; `~/examples/aletheTests/QFUFTests` contains
    the experimental data (not being tracked by Git, just on Arjun's 
    personal laptop). `~/examples/aletheTests/QFUFTests/Results.md` and
    all the other `.md` files in there contain a lot of information about 
    the experiments and the experimental results. This ongoing experiment
    is driving most of the issues and fixes below.

## Issues

### Tautology Checker
A checker for the `tautology` rule was added and seems to work.
- [x] Prove the `tautology` checker correct

### `ac_simp` and `aci_simp`
The checker doesn't support the `ac_simp` and `aci_simp` rules. These are
the main rules that we need to support if want to cover all of `QF_UF`.
- `ac_simp` recursively flattens ands and ors with duplicate removals.
- `aci_simp` handles either just `and` or `or`.
- `semilattice_simp` is like `aci_simp` but includes the anihilator 
property. It doesn't exist now but will in the future subsume `aci_simp`.

From the proof files in `QF_UF`, `aci_simp` occurs 713678 times.

We'll need to check these rules either by soundly converting them to 
other rules that SMTCoq supports or by extending its checker to support 
them. There is a partial implementation in 
[this](https://github.com/arjunvish/smtcoq/tree/acsimp) 
branch which is documented in 
[this](https://github.com/arjunvish/smtcoq/blob/acsimp/ACSIMP.md) file.

A solution from notes: to implement a transformation for `ac_simp`:
- Add the non-Imm version of `Flatten` to SMTCoq, with duplicate removal, and restrict it to Ands and Ors.
- Encode `ac_simp` using `Flatten`. Account for duplicates.

To-do:
- [x] Introduce a general `generate_aci_simp_subproof` that will 
      ultimately process all variants of this rule by proving the two
      sides of the equivalence as subproofs..
- [x] Make it process an `aci_simp` step for commutativity and idempotency.
- [ ] Make it process an `aci_simp` step for associativity. See 
    `~/examples/aletheTests/acisimp/testassoc_gap` for a minimal example
- [ ] Support `ac_simp`.


### Lets
`let`s are a valid SMTLIB operator (Section 6 of SMTLIB standard). `cvc5` 
doesn't generate proofs with `let`s in them since it removes them during 
parsing.

The `veriT` proofs don't do this and a vast majority (3911) of the proof 
files from the `QF_UF` benchmark set contains lets in some form.

- [ ] Currently, when a veriT proof has a let in it, say
`let x = y in F(x)`, the solver adds sub-proofs to essentially replace
these by `F(y)`. One solution would be to replace `let x = y in F(x)`
by `F(y)` and remove all `let`-related subproofs from the veriT proof. 
A specific branch of [carcara](https://github.com/HanielB/carcara) does
exactly the above in an elaboration step. So add Carcara to the pipeline 
so that it removes `let`s from the veriT proofs.


### Mixed LIA + Prop Rules
- [ ] Fully support `QF_LIA`. Currently, we are able to take the Alethe 
      LIA rules and simply pass them to the Micromega checker in Coq. 
      Issues arise when there are rewrites that have LIA and EUF mixed
      because Micromega can only work with pure LIA rules. For example, it 
      can easily prove `1 = 1` but it can't prove `2 > 1 = true` because 
      it sees a mixed logic. This is why
      cvc5's version of test 7 from the sanity check tests currently fails.


### Update to rocq
- [x] Update this branch to rocq. It currently runs coq8.13. A port   to coq8.17 is done and resides in the 
      [veritAstBackup](https://github.com/arjunvish/smtcoq/tree/veritAstBackup) 
      branch, but it has some issues. Specifically, `make` wasn't 
      installing the plug-in fully. I needed to run `make install` to have 
      it work. Investigate, fix, run all the tests and once we're sure
      that the port is sound, move all the changes from the last few 
      commits to that branch (these commits only consists of added 
      documentation and organizing of tests) and start using that one 
      (this should become back up and that should have a better name, 
      maybe `alethe`).
    - Just do this in a Claude session and run the regressions plus
      the entire QF_UF experiment again to make sure nothing has regressed.
    - Done by merging `upstream/main` into this branch, which now builds with Rocq 9.3.1. See 
      "Session 11" in `alethe/CLAUDE.md`. All regressions pass, and so do all QF_UF benchmarks 
      that passed on coq8.13.
- [ ] Re-run the entire QF_UF experiment on Rocq. Only the benchmarks that had a `true` or `false` 
      verdict on coq8.13, plus 70 that failed, have been re-checked so far. 

### Holes
- [ ] For the subset of `QF_UF` that the checker supports, it currently 
      shows that it's support for cvc5 through alethe is "better" than its 
      previous support for cvc4 (thesis benchmarks). This is because it 
      leaves a lesser number of holes over the same benchmarks. However, 
      there are still many holes, and we want to get to 0 holes. 
      Possible solutions:
    - Can we use veriT-old to elaborate all 44 holes?


## LLM Generation of Checker Correctness Proofs
There are 2 approaches to extend SMTCoq:
1. It already supports a set of proof rules for a core 
   propositional logic + LIA + BV + AX calculus. Write OCaml code 
   to reduce instances of any new rule to some combination of rules
   already supported by SMTCoq.
2. Add a checker for each new rule and prove its correctnes.

So far we have been using approach 1 for the most part. We parse the 
alethe proof using `VeritLexer`, `VeritParser` and `VeritAST` in 
`~/src/verit/` into the set of rules that SMTCoq already supports
(enumerated under `rule` in `~/src/trace/SmtCertif`). Clearly, this is 
hard: after at least half a PhD's work and even after setting
Claude Code loose on it, we have around 6000 lines of OCaml code 
(most of it in `VeritAst`) and not enough coverage - out of the 
4181 benchmarks from SMTLIB's QF_UF benchmarks, SMTCq is able to 
successfully check the proofs of only 186 produced by cvc5 and 
216 produced by verit. Potentially, fixing few of the important issues
mentioned above can increase this success rate substantially but we have 
had such hopes at many points prior and been ultimately frustrated. 

The justifications for not using approach 2 were: 
- SMTCoq already covers a core calculus of rules necessary to reason 
  about SMT solvers. All the new rules from alethe are ultimately
  reducible to one of the existing rules in SMTCoq.
- Its hard to prove the correctness of checkers for new rules in Coq. 
  The proofs must reason over SMTCoq's deep embedding and Coq's 
  shallow embedding of formulas, and this is simply harder to do 
  than writing OCaml functions over proofs (which is tedious but not
  as hard as writing these Coq proofs).

Although we have mostly been using approach 1, we haven't completely
stayed away from approach 2. We added the tautology rule
using approach 2 since its a simple enough rule to check and prove
correct. The checker was mostly easy to write and Claude Code found an
obvious bug in it and wrote the correctness of the checker in 
a 5-10 min session. If this is anything to go by (keep in mind,
tautology is one of the simplest of all the rules in the Alethe 
specification), we should explore using approach 2 more. 
Options:
- Get the latest SMTCoq version, add the veriT parser code from
the current branch and then survey: what new rules need to be 
added to the checker and how complicated each one is. Ultimately,
the checkers and the statement of their correctness need to be added 
by humans or using human supervision. We can let Claude Code lose on 
the proofs, as long as we ensure that it doesn't make any unsound
changes to the checker/proof statement code. This looks unfeasible
because certian transformation functions in `veritAst` are unavoidable
without seriously changing the infrastructure of SMTCoq. For example,
subproofs are simply not supported and can't be supported simply
by adding a checker.
- Some hybrid of both approaches. For example, branch off from the 
current branch, add a checker for all currently unsupported rules and
follow approach 2. The approach 1 set up stays and can be extended or
reduced on a case-by-case basis.

Tasks:
- [x] Ask Claude to run this experiment: scan all the proof   files,
    both from veriT and cvc5 and make a list of all the rules covered by 
    the benchmarks along with the number of occurrences of each rule and
    whether that rule is aleady supported by SmtCertif, or not. Results in `~/alethe/RuleStats.md`.