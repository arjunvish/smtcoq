# Results: QF_UF_Full

Timeout: 120s. Workers: 2. Exclude: `NEQ046_size6`.

## Proof generation

- Initial `.smt2` files: 7502
- Kept (both solvers produced a proof): 4181
- Dropped: 3321

Drop reasons:
- `status=sat`: 3142
- `cvc5=ok,verit=timeout`: 135
- `cvc5=ok,verit=not-unsat`: 19
- `cvc5=timeout,verit=not-unsat`: 13
- `cvc5=timeout,verit=ok`: 4
- `cvc5=timeout,verit=timeout`: 3
- `cvc5=crash,verit=not-unsat`: 2
- `cvc5=crash,verit=timeout`: 2
- `cvc5=crash,verit=ok`: 1

Folder size (smt2 root, after generation): 52G

## Checker results

### cvc5

- TRUE: 186
- FALSE: 4
- ERROR: 3484
- TIMEOUT: 507
- avg time: 27.70s, max time: 120.39s

### verit

- TRUE: 216
- FALSE: 1
- ERROR: 3960
- TIMEOUT: 4
- avg time: 1.06s, max time: 120.22s

## Error categories

### cvc5

Total ERROR: 3484 (categories below sum to 3484).

| Category | Count | Suggested fix |
|---|---|---|
| Unparseable Alethe token: 'evaluate' | 2087 | Add grammar support for 'evaluate' in veritParser.mly's term/argument rules (and a matching case in veritAst.ml's term type) - see CLAUDE.md's parser-gap notes |
| VeritSyntax.Debug: | VeritAst.preprocess_certif: failed to preprocess || generate_acisimp_subproof: acisimp equivalence between two ors suc | 1317 | Needs investigation - use Verit_Checker_Trace to find the first diverging step (see CLAUDE.md's established methodology) |
| VeritSyntax.Debug: | VeritAst.preprocess_certif: failed to preprocess || generate_acisimp_subproof: acisimp equivalence between two ands su | 63 | Needs investigation - use Verit_Checker_Trace to find the first diverging step (see CLAUDE.md's established methodology) |
| coqc ran out of memory (RLIMIT_AS cap / OOM) | 9 | Genuine OOM against the --mem-limit-mb ceiling on a very large proof term, not a checker bug; raise --mem-limit-mb, or treat as unverifiable at this memory budget |
| Unclassified error (no recognizable 'Error:' line in coqc output) | 4 | Needs investigation |
| VeritSyntax.Debug: | VeritAst.preprocess_certif: failed to preprocess || VeritAst.process_certif: can't process clause at id t# || process_ | 2 | Needs investigation - use Verit_Checker_Trace to find the first diverging step (see CLAUDE.md's established methodology) |
| coqc crashed/killed with no output (coqc killed by SIGSEGV with no output) | 1 | Same ite-type-gap family as the NotWellTyped Anomaly (see CLAUDE.md session 4/5) for the SIGSEGV cases; SIGKILL means the memory watchdog/RLIMIT_AS cap fired |
| Other Coq error: Anomaly "Uncaught exception Not_found." | 1 | Needs investigation |

### verit

Total ERROR: 3960 (categories below sum to 3960).

| Category | Count | Suggested fix |
|---|---|---|
| Unparseable Alethe token: 'let' | 3911 | Add grammar support for 'let' in veritParser.mly's term/argument rules (and a matching case in veritAst.ml's term type) - see CLAUDE.md's parser-gap notes |
| Unclassified error (no recognizable 'Error:' line in coqc output) | 40 | Needs investigation |
| coqc crashed/killed with no output (coqc killed by SIGSEGV with no output) | 7 | Same ite-type-gap family as the NotWellTyped Anomaly (see CLAUDE.md session 4/5) for the SIGSEGV cases; SIGKILL means the memory watchdog/RLIMIT_AS cap fired |
| Other Coq error: Anomaly "Returned a functional value in type bool" | 1 | Needs investigation |
| coqc ran out of memory (RLIMIT_AS cap / OOM) | 1 | Genuine OOM against the --mem-limit-mb ceiling on a very large proof term, not a checker bug; raise --mem-limit-mb, or treat as unverifiable at this memory budget |

See `Results_ACISimp.md` for the `aci_simp`/`ac_simp` rule analysis (kept in a separate file since
`run_experiment.py` fully regenerates this file on every run and would erase it otherwise).

