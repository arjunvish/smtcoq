# Session summary: Alethe/veriT/cvc5 preprocessing fixes

This document summarizes uncommitted work on `src/verit/veritAst.ml`,
`src/verit/veritLexer.mll`, `src/verit/veritParser.mly`, and `examples/Makefile`, plus the new
`examples/regress/` regression suite. It's meant for review before committing, and as a record
of what was found and why each change was made.

**Net result:** the `examples/regress` suite (433 `.v` files: 5 small hand-picked tests +
`sledgehammer-benchmarks`, a large corpus of real cvc5/veriT proofs from Isabelle's Sledgehammer)
went from a state where a large fraction of the sledgehammer benchmarks either crashed outright
or produced a checked-but-wrong `= false`, to **433/433 passing** — no known-unresolved failures
left in the suite.

Run it yourself with `cd examples && make test` (see "Build/test infra" below).

**Worked examples:** `examples/aletheTests/claudeTests/` has a minimal, standalone
`.smt2`/`.cvc5pf`/`.v` triple for each issue described below (see `README.md` there for the
full list) — each one is linked from the relevant section here.

## The bug-fixing arc: errors → stack overflows → wrong answers → mostly fixed

Working through the `sledgehammer-benchmarks` corpus (real-world proofs) surfaced problems in
layers, where fixing one exposed the next:

1. **Errors.** Some proofs crashed outright during OCaml preprocessing with `Debug` exceptions
   like "expecting head of clause to be either an equality or an iff" — even though the clause
   *was* one. Cause: a formula introduced earlier via an SMT-LIB `:named` tag gets rewritten to a
   `STerm` (shared-term reference) at its later occurrences; several pattern matches on term
   shape weren't dereferencing through `STerm` first, so they fell through to "unexpected shape"
   error paths. Fixed in `process_cong`, `extend_cl_aux`, and `process_subproof_aux` (see
   "get_expr/STerm dereferencing fixes" below). Worked example:
   [`sterm_cong`](examples/aletheTests/claudeTests/sterm_cong).

2. **Stack overflows.** Once those crashes were fixed, larger proofs made it further into
   preprocessing but then hit OCaml's `Stack_overflow`. Cause: `process_cong`, `process_trans`,
   `process_simplify`, `process_subproof`, `process_trivial`, and a number of helper/earlier-pass
   functions (`store_shared_terms`, `process_fins`, `process_hole`, `process_proj`,
   `process_notnot`, `replace_prem`/`process_same`, `extend_cl`) were all written as
   non-tail-recursive recursion — typically `step_result @ recurse tl` or `x :: recurse tl` —
   which builds one native stack frame per certificate step before any of it can return.
   Real proofs need to be surprisingly long (thousands of steps, not the ~100-line raw proofs
   that happen to make up the current `sledgehammer-benchmarks` corpus in this repo) before this
   actually bites, which is presumably why several of these went unnoticed even after the
   original round of tail-recursion fixes - they were only found by deliberately constructing a
   long enough proof to trigger the crash (see the worked examples below) rather than by
   anything in the existing corpus. Fixed by converting every one of these to proper tail
   recursion via an explicit accumulator (see "Tail-recursion / stack-overflow fixes" below).
   Worked examples: [`stack_overflow_cong`](examples/aletheTests/claudeTests/stack_overflow_cong),
   [`stack_overflow_trans`](examples/aletheTests/claudeTests/stack_overflow_trans).

3. **Wrong answers (`= false`).** Once proofs could run to completion, a lot of them now
   *checked cleanly but returned `false`* — the C-value SMTCoq's proof checker computes when a
   step it verified turns out to be `C._true` (checker's I-couldn't-verify-this sentinel) or the
   final clause isn't actually empty. This is the "it looks like it ran fine but the answer is
   wrong" failure mode, and it's the hardest to debug because nothing crashes or throws — you
   have to trace which step's *computed* clause diverges from its *declared* one. Three distinct,
   unrelated root causes were found and fixed here (see "Correctness fixes" below):
   - an unsound premise being carried forward during recursive trivial-clause elimination
     (`process_trivial`). Worked example:
     [`trivial_unsound_premise`](examples/aletheTests/claudeTests/trivial_unsound_premise).
   - `process_subproof`/`process_subproof_aux`'s "recover hypotheses as facts using the rest of
     the proof" trick being invalid when the subproof it processes is itself nested inside
     another subproof's body. Worked example:
     [`nested_subproof`](examples/aletheTests/claudeTests/nested_subproof).
   - `process_same` unconditionally eliminating `symm`/`not_symm` steps by aliasing, which is
     unsound for a Boolean/`iff`-typed equality (only safe for a genuine first-order term
     equality). Worked example:
     [`symm_unsound_boolean_flip`](examples/aletheTests/claudeTests/symm_unsound_boolean_flip).

4. **The remaining errors.** `get_args_isfrms` didn't support congruence over integer predicates
   (`<`, `<=`, `>`, `>=`), causing 3 files to error out — fixed (see the `get_args_isfrms` section
   below). 2 of those 3 were then fully fixed by the `process_same` fix above (which resolved the
   `false` result the `get_args_isfrms` fix had merely uncovered); the 3rd hit a separate,
   *unrelated* limitation in `cong_find_implicit_args` itself: it had no way to handle a `cong`
   step over an n-ary `+`/`-`/`*` (3+ explicit premises, one per flat argument, matching real cvc5
   output) against `Plus`/`Minus`/`Mult`'s strictly-binary internal representation — fixed too
   (see "`cong_find_implicit_args`: n-ary `+`/`-`/`*` congruence" below). Worked examples:
   [`cong_integer_predicate`](examples/aletheTests/claudeTests/cong_integer_predicate),
   [`nary_arith_cong`](examples/aletheTests/claudeTests/nary_arith_cong).

---

## Build/test infra

### `examples/Makefile`
Added a `test` target that runs the new regression suite:
```makefile
test:
	bash regress/calltests.sh $(TIMEOUT)
```
`TIMEOUT` defaults to 120 (seconds, per-file) and can be overridden: `make test TIMEOUT=60`.

### `examples/regress/` (new, untracked)
A regression suite: 8 small hand-picked tests (`test1`–`test8`, cvc5 + veriT variants) plus
`sledgehammer-benchmarks/`, a large corpus of real proofs pulled from Isabelle's Sledgehammer
runs against cvc5 and veriT (439 `.v` files total). `calltests.sh` compiles every `.v` file
under it with `coqc` (each in its own directory, since the proof/SMT-LIB file paths inside are
relative), classifies each as `TRUE`/`FALSE`/`ERROR`/`TIMEOUT`, and prints a summary. This is
the harness used to find and verify every fix below — every fix was checked against the full
regression suite (plus `examples/aletheTests/sanitychecktests`) to confirm zero regressions
before being kept.

`test1`–`test5` were here from early on; `test6`–`test8` (copies of
`examples/aletheTests/sanitychecktests/test6`–`test8`, with `LoadPath` adjusted for the one
level's difference in nesting depth) were folded in once session 2's fixes brought all of
`sanitychecktests` to passing — the 433-file counts quoted through most of this document (from
before that point) reflect the suite without them; the true final count, with everything folded
in, is 439/439.

Note: `calltests.log` (full per-file output) gets regenerated on every run and is currently
untracked along with the rest of `examples/regress/` — you may want to `.gitignore` it
specifically before committing the suite.

### `examples/aletheTests/claudeTests/` (new, untracked)
The worked examples referenced throughout this document — one `.smt2`/`.cvc5pf`/`.v` triple per
issue, following the same layout as `examples/aletheTests/sanitychecktests`. See that folder's
own `README.md` for the full list and which ones were verified to fail before the corresponding
fix (as opposed to just demonstrating the code shape the fix targets). Each one can be compiled
directly: `cd examples/aletheTests/claudeTests/<name> && coqc <name>cvc5.v`.

---

## `src/verit/veritLexer.mll`

**Bug:** a bare negative numeral like `-1` was lexed as `SYMBOL "-1"` instead of `INT (-1)`,
later failing with `SmtMaps.get_fun: function symbol "-1" not found` since `-1` isn't a declared
function symbol.

**Cause:** `-1` matches both the `int` rule and the `symbol` rule (`-` is a valid leading
character for `simple_symbol`) with the same match length; ocamllex breaks length ties by
favoring whichever rule is listed first, and `symbol` was listed first.

**Fix:** moved the `(int as i)` rule before `symbol`. Positive integers are unaffected (digits
alone can't start a `symbol` match).

Worked example: [`lexer_negative_int`](examples/aletheTests/claudeTests/lexer_negative_int).

## `src/verit/veritParser.mly`

**Bug:** cvc5 sometimes emits n-ary (3+ argument) `+`/`-`/`*`, e.g. `(+ a b c)`, but the parser
only accepted the binary form.

**Cause:** `Plus`/`Minus`/`Mult` are strictly binary constructors used throughout the codebase
(widening them would mean updating every pattern match on `term`).

**Fix:** left-fold any extra arguments into nested binary applications at parse time (sound
since `+`/`-`/`*` are left-associative):
```ocaml
| LPAREN PLUS x=term y=term ys=term* RPAREN
  { List.fold_left (fun acc t -> Plus (acc, t)) (Plus (x, y)) ys }
```
(and similarly for `MINUS`/`MULT`).

Worked example: [`parser_nary_arith`](examples/aletheTests/claudeTests/parser_nary_arith).

---

## `src/verit/veritAst.ml`

### get_expr/STerm dereferencing fixes

**Bug:** a formula introduced earlier via an SMT-LIB `:named` tag gets rewritten (by
`store_shared_terms`) into an `STerm` (shared-term reference) at its *later* occurrences — and
in some cases even at its *defining* occurrence. Several places pattern-matched directly on a
literal's shape (e.g. `Eq (Eq (x,y), Eq (a,b))`, or `Not y`) without dereferencing through
`STerm` first via `get_expr`, so a perfectly valid clause would be missed and fall through to a
generic "unexpected shape" error.

**Fixed in three places**, each now calling `get_expr` before checking shape:
- `process_cong`'s equality-congruence case (`Eq (Eq (x,y), Eq (a,b))` pattern)
- `extend_cl_aux` (premise's head literal)
- `process_subproof_aux` (each hypothesis literal, expected to be `Not y`)

Worked example: [`sterm_cong`](examples/aletheTests/claudeTests/sterm_cong) exercises the
`process_cong` site directly (confirmed via instrumentation that the clause literal really is
an `STerm` at the point `process_cong` examines it) — though note its header comment explains
why this specific file doesn't cleanly reproduce a pre-fix crash (a separate, independent
`get_expr` call in the generic fallback path happens to save this particular example). The other
two sites (`extend_cl_aux`, `process_subproof_aux`) don't have dedicated examples: constructing a
minimal proof that isn't also saved by some other unrelated `get_expr` call elsewhere in the same
code path turned out to need more real-proof structure than was practical to hand-derive
reliably — see `examples/aletheTests/claudeTests/README.md` for more detail.

### Tail-recursion / stack-overflow fixes

Converted from non-tail-recursive (`step @ recurse tl` / `step :: recurse tl`) to tail-recursive
via an explicit accumulator (built up in reverse, `List.rev`/`List.rev_append`'d at the end) in:

- `replace_prem` / `process_same` (used to eliminate `symm` steps)
- `process_cong` — this one's match arms are enormous (each derives a multi-step axiom
  expansion per congruence shape: equality, and, or, imp, xor, ite, not, predicates, uninterpreted
  functions), so every arm needed converting individually
- `process_trans`
- `extend_cl` (walks the remainder of the certificate after a subproof)
- `process_subproof`
- `process_simplify` — same story as `process_cong`: dozens of match arms (one or more per
  `_simplify` rule variant: `and_simplify`, `or_simplify`, `not_simplify`, `implies_simplify`,
  `equiv_simplify`, `bool_simplify`, `connective_def`, `eq_simplify`, `ite_simplify`, ...), every
  one needed converting
- `process_trivial` (see also the correctness fix below, in the same function)
- `store_shared_terms`, `process_fins`, `process_hole`, `process_proj`, `process_notnot` — found
  later, while building the `stack_overflow_cong`/`stack_overflow_trans` worked examples (see
  below): a large synthetic proof, built specifically to overflow the (by-then-already-fixed)
  `process_cong`, instead overflowed near-instantly, before `process_cong` even ran. It turned
  out these five earlier-in-the-pipeline passes (`store_shared_terms` is literally the first pass
  `preprocess_certif` runs) had the exact same non-tail-recursive shape and had never been
  touched by the original round of fixes. Same fix, same pattern, applied here too.

None of these change behavior on small inputs — the whole point is they compute the exact same
result, just without keeping O(number of steps) stack frames alive while doing it. Note that the
`sledgehammer-benchmarks` proofs currently in this repo's `examples/regress` corpus are all quite
short (under ~120 raw lines each) and don't actually exercise any of this — none of these
functions' non-tail-recursion is reachable by anything in the existing regression suite. The
worked examples under `examples/aletheTests/claudeTests/stack_overflow_*` are deliberately
constructed (via a generator script, not hand-written) to be long enough to demonstrate it.

**Also in `process_trivial`, two performance fixes** (needed on top of the tail-recursion fix —
otherwise large proofs would trade a stack overflow for a timeout):
- `get_cl_cog`: a hashtable built once up front, replacing repeated linear scans (`get_cl p cog`)
  over the whole original certificate every time `replace_res` needs a premise's clause.
- Early termination in the nested `process_tl` loop: once every id in `ids` (the fixed set of
  resolution steps using the current trivial clause as a premise) has been found and processed,
  the rest of the certificate is returned untouched instead of being walked to the end for every
  single trivial clause eliminated.

### Correctness fixes (the "checker returns `false`" bugs)

These are the two bugs that actually change *what gets computed*, as opposed to just how it's
computed. Both were found by: picking a file that returns `false` with no `Verit_Checker_Debug`
step-failure reported (or a `Res` step failure that doesn't match any real unsoundness on
inspection), dumping the fully-preprocessed certificate, and manually or semi-automatically
recomputing each `Res`/`Weaken` step's *actual* clause (SMTCoq's checker computes `Res`/`Weaken`
steps fresh from their premises — the "declared" clause in the OCaml-side AST is just a label,
often stale/mislabeled harmlessly, so tracing requires recomputing, not trusting, the declared
value) until the point where the real, checker-computed value diverges from what's needed.

#### 1. `process_trivial`: unsound premise carried through recursive trivial-clause elimination

`process_trivial` eliminates clauses that are "trivial" (contain some literal `x` and its
negation `¬x`, detected modulo double-negation and — since SMTCoq's atom interning
canonicalizes the direction of first-order equalities — modulo equality symmetry too). Each use
of an eliminated clause gets patched: a `Weaken` step re-derives the needed content from an
alternate premise, followed by a `Res` step.

Sometimes eliminating a trivial clause reveals that its *replacement* is *also* trivial (a
recursive cascade). In that case the old code carried forward `pids` — the eliminated clause's
own original co-premises — as extra premises on the final `Res` step of the *next* level of the
cascade, on the theory that they might still be needed.

**The bug:** by the time the cascade reaches that next level, the `Weaken` step already fully
accounts for everything needed (that's what makes it a valid weakening — a superset). The
carried-forward `pids` premise no longer has any literal left to cancel against. SMTCoq's `Res`
checker (`C.resolve` in `State.v`) folds premises pairwise and, if a fold step finds *no*
complementary literal pair, collapses to `C._true` — the checker's "give up" sentinel — right
there. That step still checks out as *valid* (`C._true` is a valid — if useless — weakening of
anything), so nothing crashes; it just means the certificate no longer concludes the empty
clause at the end, and the overall check returns `false` with no specific step ever flagged as
failing.

**Fix:** don't carry `pids` forward in the recursive case — set it to `[]` instead of
`remove t1i p3`.

**Impact:** verified via `Verit_Checker_Debug`, tracing, and full-suite regression checks. Fixed
11 files (mostly the `sledgehammer-benchmarks/isabelle-mirabelle/BO_cvc42` cluster, all sharing
the same cvc5-emitted "Or-congruence over a symmetric equality" proof shape), zero regressions.

#### 2. `process_subproof`: subproofs nested inside subproofs

`process_subproof_aux` turns a `subproof ... discharge` block into flat `Andn`/`Andp`/`Res`
steps by using `pi3` — whatever remains of the *current* certificate scope after the subproof —
as the carrier for recovering the subproof's hypotheses as proven facts. This requires `pi3`'s
last step to be the certificate's *true final derivation* (extended with this subproof's own
residue disjunct) — otherwise the hypothesis-recovery step leaves genuine leftover literals in
its result.

That invariant holds for a subproof written directly in the source proof (its `pi3` really is
the rest of the whole certificate). It does **not** hold for a subproof introduced by
`process_simplify`'s `simplify_to_subproof` helper (used to elaborate `equiv_simplify` steps)
when that elaboration happens to sit *inside* another subproof's body — there, `pi3` is only the
sibling steps within that enclosing body, whose last step is just some arbitrary intermediate
derivation, not the true final conclusion. This was already flagged as suspect in the code
itself, in a comment on the old recursive call: `(* TODO: this line handles subproofs inside
subproofs but seems to generate checker failures. Need to verify. *)`.

Same failure signature as bug #1: every individual `Res`/`Weaken` step involved remains locally
valid (`Verit_Checker_Debug` reports no step failure), the certificate just no longer concludes
the empty clause.

**Fix:** rather than touching `process_subproof_aux`/`extend_cl` (both delicate, and used by
every subproof, not just the problematic nested ones), added `hoist_nested_subproofs`: a
self-contained structural pass that hoists every `SubproofAST` found nested inside another
`SubproofAST`'s body out to become that subproof's sibling, immediately preceding it —
recursively, so that no subproof's own body contains another one by the time `process_subproof`
runs. This is purely a reordering of steps in the flat list; ids are untouched and every
cross-reference between steps remains valid, since hoisted steps only move strictly earlier.
Once hoisted, a subproof's own `pi3` naturally extends through the formerly-enclosing subproof
and beyond, all the way to the true end, restoring the invariant `process_subproof_aux` depends
on. Wired into the pipeline right before `process_subproof`:
```
let c9' = hoist_nested_subproofs c9 in
let c10 = process_subproof c9' in
```

**Impact:** fixed the remaining 6 files that were returning `false` with no step failure
reported (all sharing the same shape: one `anchor`/subproof containing two `equiv_simplify`
steps in its body). Zero regressions.

#### 3. `process_same`: unsound unconditional elimination of `symm`/`not_symm`

`symm`/`not_symm` alethe steps, parsed to `SameAST`, were previously always eliminated outright:
every downstream reference to the `symm` step's own id got rewritten straight to its premise's
id (`replace_prem`), on the theory that a clause and its symmetric-equality flip are "the same"
to the checker.

**The bug:** that's only true for a genuine first-order *term* equality — SMTCoq's atom
interning canonicalizes its direction via `Atom.mk_eq_sym` (confirmed directly in
`process_term_aux`'s `Eq` case in `veritAst.ml`: `mk_eq_sym` is reached only when both sides
intern as non-`Tbool` `Form.Atom`s). For a Boolean/`iff`-typed equality between two formulas,
`process_term_aux` instead builds a plain `Fiff` form, and `Fiff`'s own hash-consing
(`HashedForm.equal` in `smtForm.ml`) compares arguments *positionally*, with no normalization of
order — so `Eq(P,Q)` and `Eq(Q,P)` are two distinct, order-sensitive literals there. Blindly
aliasing the `symm` step's id to its un-flipped premise silently feeds the wrong-direction
literal into any downstream step that specifically needed the flip to find its resolution pivot
— found via a real sledgehammer-benchmarks proof where cvc5 emits an explicit `symm` step to
flip an `all_simplify`-produced equality before combining it with an `equiv_pos2` step that
needs the other direction. Same failure signature as bugs #1 and #2: every individual step
remains locally valid (`Res` steps are unconditionally sound regardless of which pivot, if any,
they find), so `Verit_Checker_Debug` reports no step failure — the certificate just silently
stops concluding the empty clause.

**Fix:** added `eq_is_symmetrized`, which mirrors `process_term_aux`'s own `Eq` case to detect
whether a given equality is a genuine, direction-canonicalized term equality. When it isn't,
`process_same` now builds an explicit, checker-verified derivation of the flipped clause (a new
`build_eq_symm_tautology` helper deriving the tautology `~(p=q) \/ (q=p)` via the
`Equp1`/`Equp2`/`Equn1`/`Equn2` axiom-resolution pattern used throughout `process_cong`) instead
of aliasing ids.

Getting the axiom shapes right needed care: an earlier draft of this fix (verified to fix its 2
target files) caused a large regression (16 files, including the simplest sanity tests) because
`Equp1AST`/`Equp2AST`'s exact literal polarities were transposed. The correct shapes were
re-derived directly from the Coq-level checker (`check_BuildDef`/`check_BuildDef2` in
`src/cnf/Cnf.v`, not just the OCaml-side CNF generator in `smtCnf.ml` — the checker recomputes
each step's clause fresh from its first literal alone, ignoring the rest of what's declared, so
the shape must match the checker byte-for-byte) and cross-checked against existing, tested,
non-degenerate usages elsewhere in `process_cong`.

A second, narrower issue surfaced during regression testing: `SameAST` is overloaded in the
parser — it's produced not just for `symm`/`not_symm` but also for `cont` (contraction),
`reordering`, and `factoring`, none of which carry any equality-direction meaning (they just
restate an earlier clause's literals, deduplicated/reordered, for which aliasing is always
sound regardless of clause shape). Since `SameAST` doesn't record which of these five rules
produced it, `process_same` now only takes the new direction-aware path when the clause is
unambiguously a singleton equality that isn't already direction-safe, falling back to the old,
always-sound aliasing for anything else (multi-literal clauses, or a singleton that isn't an
equality) — this exact gap broke a sanity test (`test4`, which uses `reordering`) during
development.

A third issue surfaced empirically: building the full tautology derivation for a `symm` step
whose equality involves a bare Boolean constant (`true`/`false`) made `test1` (and only `test1`)
return `false`. The first fix attempt was a pragmatic dodge — `eq_safe_to_alias` fell back to the
old (in-general-unsound) aliasing whenever either side of the equality was a bare `true`/`false`
constant — but follow-up investigation (below) showed this dodge wasn't actually sound either
(confirmed via a faithful minimal reduction of `test1`'s shape closed with plain `resolution`
instead of `test1`'s own `trans`: it *still* returned `false` even with the fallback in place,
because `trans`'s premise-reordering happens to tolerate either direction while `resolution`
doesn't). That dodge has since been replaced by the real fix, described next.

**Root-cause investigation and the real fix.** Asked to find a general fix rather than live with
the aliasing dodge, the first thing this surfaced is that the bug isn't specific to `process_same`
at all: a `:rule trans` step, using `process_trans` directly (existing, tested, long-standing
code, completely bypassing anything added this session), failed identically on the exact same
`(not true)`/`false` pair.

Pinning down the actual mechanism required more than reading source and hand-simulating the
checker — that approach hit real dead ends (e.g. a hypothesis that literal `0`, the checker's
reserved "give up" sentinel `Lit._true`, collides with genuine positive occurrences of the `true`
atom via `State.v`'s `insert`/`C._true` short-circuit turned out to be unreachable from the main
checking path, since `S.set`'s `sort` call uses `insert_no_simpl`, not `insert`). So a new
diagnostic tool was built: **`Verit_Checker_Trace <smt2> <cvc5pf>`** (mirrors
`Verit_Checker_Debug`'s invocation), added via:
- `Trace.v`: a new `Euf_Checker.checker_trace` definition (plus its `Register ... as ...` line,
  required for `Coqlib.lib_ref`-based OCaml lookup - easy to miss, cost real time here) that,
  unlike `checker_debug` (which stops at the first "likely failed" step and only reports a step
  *number*, established earlier this session as unreliable to map back to source), walks every
  step and returns the checker's own freshly-computed clause (raw literal ints, not the
  OCaml-side declared one) at each one, plus the root clauses and final answer position.
- `smtCommands.ml`/`coqTerms.ml`/`verit.ml`/`g_smtcoq.mlg`: OCaml plumbing mirroring
  `checker_debug`'s existing pattern, but printing the raw result via Coq's own pretty-printer
  (`CoqInterface.pr_constr_env`) instead of decoding it - avoids writing a custom Coq-value
  decoder entirely.

Tracing the minimal `(not true)`/`false` reproduction with this tool showed the derivation's
final answer clause was `[4; 0]` - literal `4` was `a0`'s own *unflipped* fact, literal `0` was
`Lit._true` (the give-up sentinel) - and, critically, that only 2 real Coq-level steps existed for
what should have been a ~9-step derivation (`x1..x7,t1,t2`). That was the actionable clue: OCaml's
`process_unused` pass showed the SAME shrinkage, and dumping the certificate immediately before it
(right after `process_trivial`) showed why - **`process_trivial` had eliminated `x3`, `x6`, and
`x7` entirely as a "trivial" clause** (one containing some literal and its negation), replacing
`t1`'s two-premise resolution (`[x7; a0]`) with a single-premise one (`[x9]`, a `Weaken` of `a0`
alone). A single-premise `:rule resolution`, per `VeritSyntax.mk_clause`'s `Reso` case, compiles
to `Same` - a pure id alias, not a genuine resolve - so `t1` silently became an alias for `a0`'s
own *unflipped* clause, discarding the derivation's entire purpose.

`process_trivial`'s trivial-clause detection (`neg_mod_dneg_symm`, built on `eq_mod_dneg_symm`)
already had - and needed - the same kind of guard as `eq_is_symmetrized`: for a *Boolean/`iff`*
equality, `Eq(P,Q)` and `Eq(Q,P)` are NOT interchangeable, so a clause containing
`Not(Eq(P,Q))` and `Eq(Q,P)` must not be treated as a complementary (trivial) pair the way it
correctly would be for a genuine first-order term equality. `eq_mod_dneg_symm`'s `Eq,Eq` case
*did* have exactly this guard (an inline `is_term` helper) - but its fallback branch was backwards:

```ocaml
let is_term = (fun x -> match snd (process_term_aux x) with
                        | Form.Atom h -> (match Atom.type_of h with Tbool -> false | _ -> true)
                        | _ -> true) in   (* WRONG - should be false *)
```

`is_term`'s job is "does this operand intern as a genuine first-order term atom" (only then is
the equality's direction canonicalized and safe to treat as symmetric). But its fallback,
`| _ -> true`, defaulted to "yes, treat as a term" for anything that *doesn't* intern as
`Form.Atom` at all - which includes bare Boolean constants (`True`/`False` intern as `Form.Form`)
and negated/compound formulas (intern as `Form.Lit`/`Form.Form`). So whenever *both* sides of a
Boolean equality happened to be constant-or-negated-constant - exactly `(not true)` vs `false` -
`is_term` wrongly returned `true` for all four operands, `eq_mod_dneg_symm` wrongly allowed the
symmetric (flip-permitted) comparison, and `process_trivial` wrongly judged `Not(Eq(P,Q))` and
`Eq(Q,P)` as complementary. Bare declared Boolean *variables* never hit this, since they DO intern
as `Form.Atom` and take the correct branch - which is exactly why every earlier reproduction using
a plain variable on one side worked fine, and only the both-sides-constant shape broke.

**Fix:** flip the fallback to `| _ -> false`, matching `eq_is_symmetrized`'s already-correct
convention. With this in place, `process_trivial` no longer wrongly eliminates the derivation, and
the earlier `eq_safe_to_alias`/`is_bool_const` dodge in `process_same` is no longer needed at all -
removed entirely, so `process_same` now just calls `eq_is_symmetrized` directly.

**A separate, still-open issue found along the way:** `process_trans` itself - independent of this
fix, and of `process_trivial` - also fails on a raw `:rule trans` over `(not true)`/`false` (no
`symm` involved). Tracing shows `process_trans`'s own axiom-construction produces a degenerate
single-premise result directly (`t1 = Res[a0]`, immediately aliased same as above) rather than
building the expected multi-step derivation - a different bug in `process_trans`'s "reord" branch
(which already looked suspicious earlier: it tags content matching `Equp1AST`'s ground-truth shape
with the `Equp2AST` tag, a mismatch never fully reconciled). This is *not* fixed by the
`is_term` fix above, and is not exercised by anything in `examples/regress` (no real proof asks
`trans` to flip a bare-constant equality) - a genuine, separate, lower-priority gap, left for a
future session; `Verit_Checker_Trace` is the tool to pick it back up with.

**Impact:** fixed all 3 remaining `false` files in the suite, including
`Green_cvc42/x2020_07_31_07_55_13_484_7016530cvc5.v` (previously investigated extensively and
set aside as unresolved — see git history for that investigation's details) and the 2
`HOL-Library` `BuildDef2` files the `get_args_isfrms` fix below had merely uncovered (see that
section). Zero regressions across the full 433-file suite plus
`examples/aletheTests/sanitychecktests`. Worked example:
[`symm_unsound_boolean_flip`](examples/aletheTests/claudeTests/symm_unsound_boolean_flip).

---

## Final state

```
examples/regress:            433 total, 433 True/OK, 0 False, 0 Error, 0 Timeout
examples/aletheTests/sanitychecktests: test1–5 (cvc5 + veriT) all = true
```

### `get_args_isfrms`: congruence over integer predicates (`<`, `<=`, `>`, `>=`)

**Bug:** `cong_find_implicit_args` calls `get_args_isfrms` on a `cong` step's conclusion to work
out the congruence's implicit argument-position equalities (e.g. for `f x T b = f y T a` derived
from `x=y` and `a=b`, it needs to know `f`'s argument list to line premises up with positions).
`get_args_isfrms` knows how to list arguments for `And`/`Or`/`Imp`/`Xor`/`Eq`/`Ite`/`App`, but its
`Lt`/`Leq`/`Gt`/`Geq` arm just raised `Debug "congruence over integer predicates unsupported"`
unconditionally — congruence over an integer inequality (e.g. proving `(>= a b) = (>= c d)` from
`a=c` and `b=d`, which real cvc5 proofs do routinely as part of normalizing linear arithmetic)
gave up immediately instead of listing `[x; y]` the same way the `Eq` arm does one case above it.

**Fix:** extended that arm to return `[x; y]` (tagged formula-vs-term the same way `Eq` does).
This is sound despite inequalities not being symmetric like `=` is, because nothing downstream
treats the relation as symmetric on `get_args_isfrms`'s account: `cong_find_implicit_args`'s own
symmetry-aware argument reversal is pattern-guarded to `Eq(_,_)` specifically (never fires for
inequalities), and the actual derivation this enables — `EqcpAST`, the fixed axiom
`x=a -> y=b -> P(x,y) -> P(a,b)` — is a generic substitutivity schema that holds for *any*
predicate `P`, symmetric or not.

**Impact.** Of the 3 `examples/regress` files that failed on this exact limitation:
- `HOL-Library/smt_verit/x2020_07_24_00_32_10_259_5099720cvc5.v` still errored at the time,
  unaffected: it hits the closely-related `cong_find_implicit_args.f: can't find implicit premise
  to congr` message via a different call path than the one this fix touches — confirmed by
  testing it before and after: identical error, byte-for-byte, both times. Root-caused and fixed
  separately — see "`cong_find_implicit_args`: n-ary `+`/`-`/`*` congruence" below.
- `HOL-Library/smt_cvc4/x2020_07_23_16_01_56_200_5114158cvc5.v` and
  `HOL-Library/smt_verit/x2020_07_23_15_35_20_861_5083584cvc5.v` no longer crash during
  preprocessing, but at that point ran to completion and returned `false` instead of `true` —
  a *different*, previously-masked bug this fix's crash had been hiding (`Verit_Checker_Debug`
  reported `Step number 30 (BuildDef2) of the certificate likely failed` for both — same step,
  consistent with these two being cvc4/veriT proof variants of the same underlying Isabelle
  lemma). Root-caused and fixed separately — see `process_same`'s correctness fix above; both
  files now pass.

Net effect on the suite: this fix alone changed `False` 1→3 and `Error` 3→1 (uncovering, not yet
fixing, two further bugs); combined with `process_same`'s fix and `cong_find_implicit_args`'s
fix below, the suite is now at 433/433 True/OK.

Worked example: [`cong_integer_predicate`](examples/aletheTests/claudeTests/cong_integer_predicate) —
verified to hit the exact same `Debug` message, word-for-word, as the real `examples/regress`
failures before this fix, and to pass after it.

### `cong_find_implicit_args`: n-ary `+`/`-`/`*` congruence

**Bug:** cvc5 emits a `cong` step over an n-ary `+`/`-`/`*` with one explicit premise *per flat
argument* — e.g. `(+ a b c) = (+ a' b' c')` derived from 3 premises `a=a'`, `b=b'`, `c=c'`. But
`Plus`/`Minus`/`Mult` are strictly binary constructors here (`veritParser.mly` left-folds n-ary
`+`/`-`/`*` into nested binary applications at parse time — see the `veritParser.mly` section
above), so `get_args_isfrms` only ever reports 2 arguments for such a node, however many premises
cvc5 actually supplied. `cong_find_implicit_args`'s normal matching — walk argument positions
one at a time, consuming at most one explicit premise per position, falling back to implicit
reflexivity for any position where the argument is syntactically unchanged — has no way to
consume 3+ premises against a 2-argument node: once it runs out of *positions* while premises
remain, it gives up with `cong_find_implicit_args.f: can't find implicit premise to congr`, the
one error left in the suite (`HOL-Library/smt_verit/x2020_07_24_00_32_10_259_5099720cvc5.v`,
step `t6`: exactly this shape, `(+ e1_d (* -1 e2_d) (* -1 (+ e1_d (* -1 e2_d)))) = ...` derived
from 3 premises against cvc5's own 3-ary `+`).

**Fix:** a new `fold_nary_arith_prem`, called whenever `fx`/`fy` are both `Plus`/`Minus`/`Mult`
and there are more than 2 premises. Since our left-folded term is `Plus(Plus(...,argN-1),argN)`
and premise `k` (1-indexed) proves flat argument `k`'s equality (cvc5's own convention), this
recursively folds the first `n-1` premises against the left subtree — inserting one synthetic
`EqcoAST`+`ResoAST` congruence step per fold, in the exact shape `process_cong`'s own "no implicit
equalities" case already builds for a genuine 2-ary node (and confirmed correct by that code's
own passing tests, e.g. this same file's `t12`/`t15`, real 2-ary `+`/`>=` congruences) — down to
exactly one combined id+equality for the left subtree, which is then paired with the untouched
last premise as the *2* logical premises `Plus`/`Minus`/`Mult`'s own binary structure needs. That
pair is handed back as `cong_find_implicit_args`'s ordinary return value, so the rest of the
(already correct) machinery — including the top-level `process_cong` caller that builds the
final, outermost congruence step — runs completely unchanged.

Getting the emitted certificate's step *order* right needed a fix of its own during testing: a
first draft built each fold's two new steps by consing them onto the front of the recursively-
obtained step list (`newstep :: recursive_steps`), which put a step *before* the dependency
(from the recursive, deeper fold) that it itself resolves against — `VeritSyntax.mk_clause`
failed with `get_clause: clause number ... not found` when it tried to process the later step
before its premise had been inserted. Fixed by appending instead (`recursive_steps @ [newsteps]`),
matching the forward, dependency-first ordering `build_eq_symm_tautology` (this session's other
multi-step derivation-builder) already uses, and that every caller of this kind of step-list
already expects (each consumed via `List.rev_append` onto a reverse accumulator).

**Impact:** fixes the single remaining `examples/regress` `Error`. The suite is now **433/433**,
verified with zero regressions. Worked example:
[`nary_arith_cong`](examples/aletheTests/claudeTests/nary_arith_cong) — verified to hit the exact
same `Debug` message as the real failure before this fix (a minimized version of the same shape:
3 explicit premises for a 3-ary `+`, written with explicit double-nesting - `(+ (+ a b) c)` - in
the smt2 file's own assertions specifically to stay clear of a separate, pre-existing, unrelated
limitation: `smtlib2_genConstr.ml`, the parser for the *smt2 file's own* root assertions, only
recognizes binary `+`/`-`/`*`, unlike `veritParser.mly`'s proof-file parser which already
handles n-ary via left-folding; not investigated further since it isn't exercised by anything in
`examples/regress` and wasn't part of what this fix needed to address), and to pass after it.

---

## Session 2: fixing the sanity-check suite (`examples/aletheTests/sanitychecktests`)

Follow-on session, after `examples/regress` reached 433/433. `sanitychecktests` (`test1`–`test8`,
cvc5 + veriT variants, `Notes.md` in that folder) is a separate, much smaller, hand-picked suite
that predates `examples/regress` and exercises different proof shapes (in particular, heavy use
of `hole :args (ARITH_POLY_NORM ...)` for arithmetic normalization, and deeply nested
`ite`/`and`/`imp` structure from `bool_simplify`/`all_simplify` elaboration). Three of its
tests were still failing going into this session: `test6cvc5`, `test7verit`, `test7cvc5` (plus
`test8cvc5`, which turned out to share `test7cvc5`'s root cause). **Net result: all 8 tests now
pass** (`test1`–`test5`, `test6cvc5`/`test6verit`, `test7cvc5`/`test7verit`,
`test8cvc5`/`test8verit`), verified with a full, clean 433/433 `examples/regress` run on top —
zero regressions from either fix below.

### `src/lia/lia.ml`: `Fiff`/Micromega representation mismatch

**Bug:** `smt_Form_to_coq_micromega_formula` (the OCaml-side translator from SmtCoq's `Form.t` to
Micromega's certificate-construction formula type, used when building a `hole
:args (ARITH_POLY_NORM ...)` step's LIA certificate) translated `Fapp (Fiff, [f1; f2])` using
Micromega's own native `IFF` constructor. But `Lia.v`'s *check-side* `build_hform` — which
re-derives the same formula from scratch when *verifying* the certificate — has no `Fiff` case
using `IFF` at all; its `Fiff a b` case manually expands to
`AND (OR f1' (NOT f2')) (OR (NOT f1') f2')`. A LIA certificate is built (in OCaml) against
whichever CNF shape `tauto_lia`'s own conversion of the *build-side* formula produces; if the
build-side formula uses a differently-structured connective than the check-side formula for
the *same* logical content, Micromega's certificate — sound only against its own CNF, not up to
logical equivalence — doesn't verify against the check-side's different CNF shape. Concretely:
whenever an `ARITH_POLY_NORM` fact's top-level shape was an iff-of-equalities (e.g.
`(y = (1+x)) = (x = ((-1)+y))`, or the degenerate `(not true) = false`), the OCaml side built a
certificate for `IFF(...)`'s CNF while the Coq side re-derived and checked against
`AND(OR,OR)`'s CNF — a structural mismatch, not a certificate-strength problem, so the check
simply failed regardless of how good the underlying LIA reasoning was.

**Fix:** changed the `Fapp (Fiff, l)` case to manually construct
`AND (IsProp, OR (IsProp, f1, NOT (IsProp, f2)), OR (IsProp, NOT (IsProp, f1), f2))`, mirroring
`build_hform`'s Coq-side expansion exactly instead of using Micromega's `IFF`.

**Impact:** this single fix resolved **two** of the three failing tests directly —
`test8cvc5` (whose `hole`-heavy proof hits exactly this shape at several steps) and,
unexpectedly, `test7cvc5` too (originally flagged by the user as the one most likely to need an
"involved solution" and saved for last — it turned out to be fixed as an incidental side effect
of this same root-cause fix, needing no dedicated work of its own once this was found).
Verified via 4 hand-built minimal reproductions (an iff-of-term-equalities case, the simplest
possible `(x=y)=(y=x)`, a genuine-non-tautology control case confirmed to still correctly fail,
and a `(x=y)=((x-y)=0)` case) before touching the real tests, then against `test7cvc5`/`test8cvc5`
themselves, then against the full 433-file `examples/regress` suite (zero regressions).

**Superseded (a later session):** the fix above works, but it never sat quite right - `lia.ml`
itself carried a comment admitting the manual expansion's own necessity wasn't fully understood,
just that it fixed the tests. Revisited later: `IFF` is a genuine, first-class `GFormula`
constructor in Coq's own `Tauto.v` (`IFF : GFormula k -> GFormula k -> GFormula k`), with its own
dedicated CNF conversion (`rxcnf_iff`) - not something `build_hform` is *forced* to hand-simulate
via `AND`/`OR`, unlike `Fxor`, for which `GFormula` genuinely has no native counterpart at all.
`Fimp` already uses native `IMPL` on both `lia.ml` and `build_hform`'s sides, and that pairing
works - so "the same native Micromega connective, consistently, on both the build and check
sides" already the pattern every connective but `Fiff` and `Fxor` follows. Made `Fiff` consistent
with it too: `lia.ml`'s `Fapp (Fiff, l)` case now builds `IFF (IsProp, f1, f2)` directly (no more
manual expansion, no more uneasy comment), and `build_hform`'s `Fiff` case now returns
`IFF f1' f2'` instead of manually expanding to `AND (OR ...) (OR ...)`. This is a genuinely
*different* code path from the fix above, not just a renaming - `rxcnf_iff` is its own,
polarity-specialized CNF construction (recursing into each side with several different polarity
combinations), not "expand to `AND`/`OR` then run the ordinary path" - so it needed its own fresh
verification rather than inheriting the original fix's. Verified against `test7cvc5`/`test8cvc5`
specifically (the tests that caught the original bug) plus the full 439-file `examples/regress`
suite and all 8 sanity tests, zero regressions.

### `src/verit/veritAst.ml`, `extend_cl_aux`: `Nequ2AST` axiom polarity

**Bug:** the `Nequ2AST, Not (Eq (x, y))` case of `extend_cl_aux` (used when a subproof-discharge
needs to re-derive an axiom-clause form of a premise's negated equality) declared
`(Equn1AST, [Eq (x, y); x; Not y])`. Per this session's independently-verified ground truth for
these axiom shapes (cross-checked against `check_BuildDef`/`check_BuildDef2` in `src/cnf/Cnf.v`
and existing, tested, non-degenerate usages elsewhere in `process_cong`),
`Equn1AST(A,B) = [Eq(A,B); Not A; Not B]` — the declared clause had `A` (`x`) instead of `Not A`
(`Not x`) as its second literal, an outright polarity error.

**Fix:** `(Equn1AST, [Eq (x, y); Not x; Not y])`.

**Impact:** a genuine, independently-confirmed correctness fix (verified against the full
433-file suite plus all 8 sanity tests, zero regressions) but not, on its own, sufficient to
resolve any test that was still failing at the time it was found — kept regardless, since an
incorrect axiom-shape declaration is a latent bug even when nothing currently exercises the
specific path that would expose it.

### `src/verit/veritAst.ml`, `process_cong`'s `Or`-congruence case: premise-fold ordering

**Bug:** `test6cvc5` (and, independently, `test7verit`) kept returning `false` after both fixes
above, with no individual step ever flagged as invalid by `Verit_Checker_Debug` — the same
"checks out step-by-step but doesn't conclude the empty clause" signature as the three
correctness bugs fixed in the previous session (`process_trivial`'s `pids`, `process_subproof`'s
nested-subproof `pi3`, `process_same`'s unconditional `symm` aliasing). Diagnosing it needed a
new tool: **`Verit_Checker_Trace`**, which walks every checker step and dumps its *actual,
freshly-computed* clause (raw literal ints) rather than the declared/OCaml-side one — added via
a new `Euf_Checker.checker_trace` in `src/Trace.v` plus OCaml plumbing mirroring
`Verit_Checker_Debug`'s existing pattern in `src/trace/smtCommands.ml`/`coqTerms.ml`/
`src/verit/verit.ml`/`src/g_smtcoq.mlg`. Tracing `test6cvc5` showed the final computed clause was
`[_true; _true]` (the checker's give-up sentinel, twice) instead of empty, and pinpointed the
first step where a `_true` literal appeared: a 6-premise `Res` step built by `process_cong`'s
`Eq (Or xs, Or ys)` case, deriving one direction of an Or-congruence over 3 disjuncts.

That builder (see the code's own numbered comments) constructs, for `x1 ∨ x2 ∨ x3 = y1 ∨ y2 ∨ y3`:
an `orp` unfold of the source `Or`, then — as two *separate, grouped* batches — every changed
disjunct's `eqp2`-based substitution fact (`xi → yi`), followed by every disjunct's `orn`-based
projection fact (`yi → Or ys`), all folded together via one N-ary `Res`. In `test6`'s specific
instance, disjunct 2 (`Not (g (f x))`) is *unchanged*, while disjunct 3 substitutes to `g (f x)`
*positively* — i.e. the *substituted* value of one disjunct happens to coincide, up to negation,
with the *unchanged* value of a different, unrelated disjunct. SmtCoq's checker-side `resolve`
(`src/State.v`) is a sorted-merge, single-pivot-per-pairwise-fold algorithm: given two clauses,
it scans in sorted literal order and stops at the *first* complementary pair it finds, merging
everything else via a dumb union (`or`) with no further cancellation. When the grouped ordering
hands a single fold step *two* simultaneous valid complementary pairs (the intended one, plus
this accidental cross-disjunct collision), `resolve` cancels whichever sorts first and leaves the
other pair's literals stuck, uncancelled, in the result — residue that nothing downstream happens
to clean up, ultimately collapsing the derivation to `_true` instead of the declared clause. Every
individual step stays locally valid (a `_true` weakening is still sound), so nothing crashes and
`Verit_Checker_Debug` reports no failing step — exactly the established "checks out, wrong answer"
signature.

**Fix:** rebuilt the premise list to interleave *by disjunct position* instead of by phase: for
each position `k` in turn, emit (if the disjunct changed) its `eqp2`/`eqp1` substitution fact
immediately followed by its own `orn` projection fact, before moving to position `k+1` — rather
than "all substitution facts, then all projection facts". This guarantees each position's
temporary literals are fully consumed (replaced by `Or ys`/`Or xs`) before a *later* position can
introduce a value that might collide with an *earlier*, not-yet-processed literal, so no single
two-clause fold is ever handed more than one complementary pair. Applied symmetrically to both
directions of the derivation (`resi1`'s `eqp2`/`ornis1` and `resi3`'s `eqp1`/`ornis2`). As a
simplification enabled by the same rewrite, the `orn` projection facts are now built directly via
`List.mapi` over the (non-deduplicated) argument list at each position, rather than deduplicating
via `to_uniq`/`findi` first — `OrnAST`'s projection is inherently positional, so per-position
generation needs no separate value-based lookup, and a redundant extra projection fact for a
duplicate value is harmless (merges away same as any other case).

**Impact:** fixes `test6cvc5` (confirmed via the `Verit_Checker_Trace`-observed `[_true; _true]`
residue before the fix). Verified against the full 433-file `examples/regress` suite, zero
regressions. Worked example:
[`or_cong_collision`](examples/aletheTests/claudeTests/or_cong_collision) — a standalone copy of
`test6cvc5`'s exact proof shape, confirmed to return `false` before this fix and `true` after it.

**Correction:** `test7verit` was *initially* (incorrectly) reported fixed by this same change too,
based on it also hitting `false → true` in one run — that was a verification mistake (checking
`coqc`'s exit code and `.vo` production, neither of which catches `Verit_Checker` completing
"successfully" while still printing `= false`; the correct check, matching what
`examples/regress/calltests.sh` itself does, is grepping the output for `= true`/`= false`, since
`Verit_Checker`, unlike a hard `Qed`, does not fail the file just because the checker computed
`false`). Caught when the user re-ran `sanitychecktests/calltests.sh` directly. `test7verit` was
still failing at the time; re-diagnosing it led to the `Reso`/`ThReso` investigation below
(itself later found to have been chasing a false lead), and eventually to the `Ite1AST` and
`mkCongrPred` fixes further down, which are what actually got it passing.

### Dead end investigated and ruled out: `mk_clause`'s `Reso`/`ThReso` premise order

Re-diagnosing `test7verit`'s `t6` (`th_resolution :premises (h1 t2 t5)`) by hand-decoding the
checker's own literal integers (`Form.to_lit`, `is_pos = is_even`) for `h1`, `t2`, `t5` appeared
to show that resolving premises in veriT's *listed* order has no valid pivot between `h1` and
`t2`, and that a general fix — reordering `Reso`/`ThReso`'s premise list so each fold always has
a pivot before calling `C.resolve` (`State.v`), which otherwise gives up and collapses to the
checker's `C._true` sentinel — was needed. That diagnosis missed that `Threso`'s handling
(unlike `Reso`'s) already reverses the premise list via `List.rev` *before* folding: the actual
fold order is `t5, t2, h1`, not `h1, t2, t5`, and re-simulating against that *real* order finds a
clean pivot at every step — `t6` was never actually broken. A fix along these lines was built and
briefly kept (verified sound, zero regressions) before this was caught; once caught, it was
reverted rather than kept as unused insurance, per the standing project preference to avoid
touching `veritSyntax.ml` (a file shared by every proof rule) without a demonstrated need.
`test7verit`'s real remaining failures were the `Ite1AST` and `mkCongrPred` bugs below.

### `src/verit/veritAst.ml`, `extend_cl_aux`'s `Ite1AST` case: wrong `ite` branch index

**Bug:** `extend_cl_aux`'s `Ite1AST, Ite xs -> (Itep1AST, [Not (Ite xs); List.nth xs 0; List.nth
xs 1])` case (used when `extend_cl` needs to re-derive an axiom-clause form of a `:rule ite1`
step that turned out to (in)directly depend on an eliminated subproof's own conclusion) used
`List.nth xs 1` — the `ite`'s *then*-branch — for `Itep1AST`'s third literal. But veriT's own
`ite_pos1` axiom (which `Itep1AST` represents) is `[Not(ite c t e); c; e]` — the *else*-branch,
`List.nth xs 2` — confirmed directly from `test7verit.pf`'s own raw, directly-parsed `ite_pos1`/
`ite_pos2`/`ite_neg1` facts (`t19`/`t20`/`t21`), which unambiguously put the else-branch third.
The three sibling cases (`Nite1AST`→`Iten1AST`, `Ite2AST`→`Itep2AST`, `Nite2AST`→`Iten2AST`)
already used the correct index each; only this one didn't.

Found by extending the from-scratch `Verit_Checker_Trace`-based diverge-finder (see the previous
section) to compare, for *every* step, its checker-side freshly-computed clause against its
declared one — the first real divergence was `x149`, a synthetic `Itep1AST` fact for a *nested*
`ite` (`ite op_0 (ite op_1 ...) (ite op_1 ...)`, from `test7verit`'s `t22`, `:rule ite1
:premises (t18)` — `t18` itself indirectly depends on an eliminated `bool_simplify` subproof,
routing `t22` through exactly this `extend_cl_aux` case). Its declared "then" literal (var 24 in
that run) didn't match what the checker's own `check_BuildDef`-family reconstruction of the same
`Ite` formula computed at the same position (var 28) — not a polarity flip, a *different atom*,
consistent with reading the wrong argument index out of `xs` entirely.

**Fix:** `List.nth xs 1` → `List.nth xs 2` in the `Ite1AST` case only.

**Impact:** confirmed via the diverge-finder that `x149` (and everything chained through it) no
longer diverges. `test7verit` still returned `false` at this point — see the next section for
the second, independent remaining bug. Verified zero regressions against the full 433-file
`examples/regress` suite plus all sanity tests. No dedicated worked example (see
`examples/aletheTests/claudeTests/README.md` for why); verified via `test7verit` itself.

### `src/verit/veritSyntax.ml`, `mkCongrPred`: `concl`/`prem_P` picked by position instead of polarity

**Bug:** `mkCongrPred` (handles veriT's `eq_congruent_pred` rule, which proves a predicate
congruence clause `[¬(p1=p1'); ...; ¬(pn=pn'); ¬P(p1,...,pn); P(p1',...,pn')]` — hypothesis
equalities negated, the old predicate occurrence negated, the new one asserted positively) picked
out the clause's last two literals by fixed *position*: `List.rev p`'s first element was always
assumed to be `concl` (the positive, new-argument occurrence) and the second always `prem_P` (the
negative, old-argument occurrence). veriT doesn't guarantee that order for a non-symmetric
predicate: in `test7verit`'s `t58` (`:rule eq_congruent_pred`, over `<=`), the clause is `[¬(a=c);
¬(b=d); (a'≤b'); ¬(a≤b)]` — the *positive* new occurrence comes *before* the *negative* old one,
the reverse of what the old position-only code assumed. That silently swapped `concl`⇄`prem_P`,
so `process_congr` (called with `Atom.atom (get_at c)`/`Atom.atom (get_at p_p)` for the now-wrong
`c`/`p_p`) built the congruence hypotheses' argument correspondence backwards — `t58` still built
*some* certificate (no crash, no `Debug` exception), just not the sound one, so the checker's own
independent recomputation for `t58` diverged from declared (same "checks out, wrong answer"
signature throughout this document): declared `[¬35-ish; ¬41-ish; 85; 87]` vs. checker-computed
`[+35-ish; +41-ish; 85; 87]` — both changed literals flipped polarity together, consistent with
`concl`/`prem_P` (and hence the two predicate arguments' old/new roles) being swapped as a pair,
not an independent single-literal bug.

**Fix:** pick `concl`/`prem_P` from the last two literals by polarity (`Form.is_pos`) instead of
fixed position — whichever of the two is positive is `concl`, the other is `prem_P`. (A second,
polarity-based implementation of `mkCongrPred` already existed in this file, entirely commented
out and calling an unused, seemingly-abandoned `process_congr_form` helper — not reused, since it
looked incomplete; this fix is a minimal, targeted change to the *active* implementation instead.)

**Impact:** fixes `test7verit`'s `t58` divergence — with both `Ite1AST` and this fix applied,
`test7verit` returns `true`. Verified against the full 433-file `examples/regress` suite plus all
8 sanity tests (`test1`–`test8`, cvc5 + veriT where applicable), zero regressions. Worked example:
[`eqcongruentpred_polarity`](examples/aletheTests/claudeTests/eqcongruentpred_polarity) — a
minimal, standalone, hand-written `eq_congruent_pred` step over `<=` with the same "positive
before negative" literal order, confirmed to return `false` before this fix and `true` after it
(the old, positional code was temporarily restored and re-verified to reproduce the failure
before finalizing this fix, rather than relying only on the reasoning above).

### Final state (session 2)

```
examples/regress:                       439 total, 439 True/OK, 0 False, 0 Error, 0 Timeout
examples/aletheTests/sanitychecktests:  test1-8 (cvc5 + veriT where applicable) all = true
```

No known-unresolved failures left in either suite as of this writing. `test7cvc5` ended up fixed
as an incidental side effect of the `Fiff`/Micromega fix (see above), needing no dedicated work
of its own; `test7verit` needed exactly two fixes (`extend_cl_aux`'s `Ite1AST` index and
`mkCongrPred`'s polarity) — a third, a `mk_clause` premise-reordering fix, was investigated and
briefly built along the way but turned out to be chasing a false lead (see "Dead end investigated
and ruled out" above) and was reverted, not kept — consistent with the original `Notes.md`
assessment that `test7` "might need an involved solution."

---

## Session 3: `examples/aletheTests/QFUFTests` fixes

Follow-on session. `examples/aletheTests/QFUFTests/otherSummary.md` records the categories of
files that fail when the checker is run over a much larger (~7,468-file) real-world corpus than
`examples/regress`'s own sledgehammer-benchmarks; each category folder there (`get_clause`,
`findi`, `get_eq`, `subproof`, `cong`, `trans`, plus the out-of-scope `invalid*`/`parserError`
character-encoding and parser-coverage categories) holds 2–3 representative benchmark files. This
session worked through `get_clause`, `findi`, `get_eq`, `subproof`, and `cong`/`trans` (skipping
`invalid*`/`parserError` as instructed — those are lexer/parser-coverage gaps, not checker bugs).

**Net result:** three genuine, general bugs fixed in `process_trivial` (all in
`src/verit/veritAst.ml` — `src/verit/veritSyntax.ml` was not touched this session, consistent with
the standing preference to leave that shared file alone absent a demonstrated need). All three were
found by the same pattern that's recurred throughout this document: a benchmark that used to crash
outright now runs to completion, and the fix is verified sound against the full 439-file
`examples/regress` suite plus all 8 `sanitychecktests` (zero regressions in both). Several of the
category's benchmarks still return `false` after their crash is fixed — each such case was traced
to a *different*, deeper, unrelated bug and is documented below as a known limitation rather than
papered over.

### 1. `process_trivial` eliminating a clause a `tautology` step still needs

**Bug:** `process_trivial` treats any clause containing some literal and its negation as
"trivial" and removes it, patching every `resolution`/`th_resolution` consumer it can find via
`find_res` (which only looks at `ResoAST`/`ThresoAST` steps) to no longer depend on it. But a
`tautology` step (`TautAST`) is checked completely differently: `VeritSyntax.mk_clause`'s `Taut`
case builds `Tautology (get_clause i, l)`, which the Coq-side checker (`check_Tautology` in
`src/cnf/Cnf.v`) verifies by reading the premise clause `i`'s own, unmodified content directly and
checking *it itself* contains a complementary pair — it isn't a resolution that could be
re-derived from a substitute. `find_res` doesn't know about `TautAST`, so a trivial clause feeding
a `tautology` step downstream gets eliminated exactly as if nothing depended on it, and the
`tautology` step is left citing an id that no longer exists in the output certificate —
`VeritSyntax.Debug`, `get_clause: clause number ... not found`.

**Fix:** a new `used_as_taut_premise` guard added to the top-level "is this clause trivial"
match in `process_trivial_aux`, checking whether any `TautAST` step downstream cites this clause
directly as a premise. Extended to `taut_protected`, which also follows the protection
*transitively* through single-premise `Reso`/`Threso` "alias" steps (which `mk_clause` compiles to
a pure id alias, `Same`, since a lone-premise resolution has nothing to resolve against) — found
necessary because the real failing benchmark had an intervening `not_not` axiom fact already
folded into a single-premise `th_resolution` by an earlier pass, with *that* step (not the
originally-trivial one) feeding the `tautology` step; `used_as_taut_premise` alone only catches a
clause's *direct* `TautAST` consumers, not this one-hop-removed case.

**Impact:** fixes the crash for both `get_clause` representative benchmarks (`get_clause/01`,
`/02`) — neither crashes anymore. Verified zero regressions against the full 439-file
`examples/regress` suite plus all 8 sanity tests.

**Known remaining limitation (both `get_clause` benchmarks, undiagnosed further):** once the crash
is fixed, both files run to completion but return `false`. Traced (via `Verit_Checker_Trace`, the
same "first appearance of literal `0` in any computed value" methodology established earlier in
this document) to a *separate*, pre-existing bug: both files have a `th_resolution` step folding
one genuinely useful premise together with `not_simplify`/`tautology`-derived premises that share
no resolution pivot with *anything* (in the concrete case: `th_resolution :premises (t8 t9 t13)`
where `t8` alone already equals the step's declared conclusion, but `t9` — a self-identity
equality — and `t13` — literally the constant `true`, i.e. `Lit._true`, the same reserved literal
`0` used elsewhere as the checker's give-up sentinel, confirmed via `Var._true := 0` in
`src/State.v` — contribute nothing). `State.v`'s `C.resolve` is a strict, sequential, sorted-merge
fold (`S.set_resolve`'s `foldi`) that, when a fold step's "held" pivot literal can't find its
complement before the other side's list runs out, silently *discards* it rather than preserving it
(traced through `resolve`/`resolve_aux`'s `Gt`-case specifically) — so `t8`'s genuinely useful
content gets dropped once it's folded against `t9`/`t13`'s vacuous ones, and the step ends up
proving only `True` instead of its declared conclusion. This is a real mismatch between veriT's
own (apparently more tolerant of redundant premises) `th_resolution` semantics and SmtCoq's strict
fold, and reappeared independently in the `get_eq` investigation below (`get_eq/01`, `/02`, and
`/03` all hit the same thing, once the separate `process_trivial` bugs documented in fix 5 below
stop masking it) — a general fix would mean changing how `mk_clause` compiles `Reso`/`Threso`
(`src/verit/veritSyntax.ml`, shared by every proof rule) and needs a soundly-designed strategy for
recognizing and skipping vacuous premises without silently dropping genuinely-needed ones; left
for a future session rather than attempted under this session's time budget.

### 2. `process_trivial`'s `weakened_ids` incorrectly threaded across unrelated eliminations

**Bug:** `weakened_ids` (accumulated within `process_trivial_aux`/`process_tl`) exists to stop a
single elimination's cascade from re-patching the same downstream step twice if it's reachable via
multiple paths within *that one* trivial-clause's own patching walk. But the code threads the same
accumulated set into the *next*, entirely unrelated top-level elimination
(`process_trivial_aux acc tl' cog weakened_ids'`, carrying `weakened_ids'` forward instead of
resetting it) — so once some step `S` has been patched once (for trivial clause `A`), it's
permanently marked "already weakened" and silently skipped by every *later* elimination too, even
when `S` genuinely depends on a second, different trivial clause `B` that also needs to be patched
out of `S`'s premise list. Found via a real proof where a 4-premise `Reso` step depended on two
independently-trivial clauses; patching it for the first left it permanently marked, so the second
patch was silently skipped, leaving `S` citing the second clause's id after that clause was
dropped — `get_clause: clause number ... not found`.

**Fix:** `weakened_ids` is now reset to `[]` when starting the *next* top-level elimination,
instead of carrying the previous one's forward. It's still threaded correctly *within* one
elimination's own cascade (including the nested "recursive trivial clause" `process_tl` call),
which is the only scope the mechanism was ever meant to cover.

**Impact:** fixes the crash for `get_eq/02` (no longer crashes; still returns `false` — see below).
Verified zero regressions against the full suite.

**A second, related bug found alongside this one:** the "found a recursive trivial clause" branch
of `process_tl` (entered whenever `replace_res` can't find a partner premise for the clause being
eliminated, and heuristically assumes this means the *consumer* step is itself also trivial and
should cascade-eliminate the same way) computed the cascade correctly — patching the consumer's own
downstream references — but then still kept the consumer's own, *unpatched* step (`replaced`, i.e.
`[s]`, unchanged) in the output via `List.rev_append replaced acc`. Since the whole point of this
branch is "this step is being eliminated exactly like the original trivial clause", keeping it
verbatim left it citing the very id that's being dropped one level up. **Fix:** don't re-add
`replaced` — `process_tl acc c1 x notx t' t1i ids_rem res pids weakened_ids''` (drop it, matching
how the original trivial clause itself is dropped by its own caller). Verified zero regressions;
without the `taut_protected` fix above this would have broken `get_clause`'s `tautology`-consuming
case (dropping a step a `tautology` step still needs) — the two fixes' scopes are complementary
(`taut_protected` prevents the *outer* elimination from starting when it would need this, so this
cascade-drop path is only ever reached for genuinely-safe-to-drop cases).

### 5. `process_trivial`'s "recursive trivial clause" cascade could crash or dangle

Two more bugs in the same area, both hit by `get_eq/01` (which used to crash outright).

**Bug A: forcing an elimination that isn't really there.** When a step `i` uses an eliminated
clause `p, ~p` but none of `i`'s *other* premises mention `p` or `~p` either, the code assumes
`p`/`~p` must have survived, uncancelled, into `i`'s own result - so `i`'s own clause should, in
turn, contain some complementary pair of its own, and can be cascade-eliminated the same way:

```
    p, ~p           i's other premises (none with p or ~p)
    -----------------------------------------------------res
                             i : y
```
```
    q, ~q, z           i's own consumers...
    ---------------------------------------res
                  (whatever used i)
```

That assumption isn't always true - `y` can genuinely have no complementary pair, even though
nothing else in `i`'s premises directly cancelled `p`/`~p`. The old code called `find_triv_lits`
on `y` regardless and crashed when it found nothing.

**Fix:** when this happens, give up on eliminating `p, ~p` entirely and leave it (and everything
that depends on it) in the certificate unchanged. This is always safe: `p, ~p` was a valid step
before process_trivial ever touched it, so leaving it alone just skips an optimization rather
than breaking anything.

**Bug B: picking a partner that's also about to disappear.** When `i` *does* have another
premise sharing `p` or `~p`, that premise (call it `t2`) becomes the replacement's own new
premise:

```
    p, ~p         q, ~q, ~p           (t2, itself trivial: has both q and ~q)
    -----------------------------res
               i : q, ~q
```

If `t2` happens to be trivial in its own right, it gets eliminated too, by a separate step of
this same pass - but nothing stopped it from being picked as a partner first, so the new step
built to replace `i` ends up citing an id that's about to be dropped.

**Fix:** exclude any candidate partner that is itself trivial (and not otherwise protected) from
the partner search.

**Impact:** with both fixes, `get_eq/01` no longer crashes. It still returns `false`, but for a
different reason - the same vacuous-premise `th_resolution` issue documented in fix 1 above,
shared with `get_clause/01`, `/02`, and `get_eq/02`/`/03` (a duplicate of `/02`) - not something
process_trivial itself is responsible for. Verified against the full 439-file suite plus all 8
sanity tests, zero regressions.

### `findi`: reversed-premise orientation in `process_cong`'s `and`/`or`-congruence handlers

**Bug:** `process_cong`'s `And`/`Or`-congruence cases assume each premise's equality literal is
always written with a fixed operand order (the "target" side's operand always in a specific
position — second, for the code as originally written). veriT/cvc5 don't guarantee this: a `cong`
step over `and`/`or` can emit a premise as `b = y` instead of `y = b`. The `And`-congruence
handler used `findi` (a linear search assuming the fixed orientation) to locate an argument's
position by value, which raises `Debug "findi: element not found"` when the orientation is
flipped — an outright crash. The `Or`-congruence handler (already restructured earlier this
session for the position-interleaving fix) uses positional `List.nth` instead of `findi`, so the
same root cause doesn't crash it — it silently builds the *wrong* `Equp1AST`/`Equp2AST` axiom
instance instead, a much more insidious failure (checks out step-by-step, wrong final answer).

**Why the equality can't just be reordered:** the natural fix would be to canonicalize the
premise's operand order once, upfront. This is unsound here: for a genuine first-order term
equality, SmtCoq's atom interning canonicalizes direction automatically (`Atom.mk_eq_sym`), but
for a Boolean/`iff`-typed equality (exactly the case for an `and`/`or`-argument congruence
premise), `HashedForm.equal`'s comparison is positional and non-symmetric — rebuilding `Eq (x, y)`
as `Eq (y, x)` produces a genuinely different, non-identical `Fiff` atom that then fails to match
the premise's own clause literal when resolved against it (the same distinction established
earlier this session for `process_same`'s `eq_is_symmetrized` fix).

**Fix:** never reorder the premise's own equality. Instead, detect *which* operand is the
target-side one and choose between `Equp1AST` (`[Not peq; x; Not y]`, the shape when `y` is the
target-side operand, as originally assumed) and `Equp2AST` (`[Not peq; Not x; y]`, when `x` is
instead) accordingly — either axiom's own shape must match `peq`'s true, unchanged operand order
for the checker's fresh-from-`peq` reconstruction to accept it. For `And`-congruence (which used
`findi`), this is factored into a new shared helper, `and_cong_prem_fact`, used by both of the
handler's two symmetric loops. For `Or`-congruence (which uses positional `List.nth`, so the
existing `findi`-based detection doesn't directly apply), the same orientation check is inlined
into both `per_pos1` and `per_pos2` directly, choosing `Equp1AST`/`Equp2AST` based on whether
`get_expr y = get_expr yk` (or the `x`/`xk` symmetric check) holds.

**Impact:** fixes the crash for the hand-minimized `findi/min` reproduction (now `= true`).
Verified zero regressions against the full 439-file suite plus all 8 sanity tests.

**Follow-on fix (`findi/01`, `/02`): duplicate disjuncts in a single `Or`-congruence.** Once the
orientation crash above was fixed, both real-world benchmarks ran to completion but still returned
`false`, due to a *separate* structural issue: genuine duplicate disjuncts within a single
`Or`-congruence's argument list (e.g. `ys` containing the same value at two different positions).
The per-position `OrnAST` projection scheme processes each position independently, consuming
`List.nth xs idx` (`per_pos1`) or `List.nth ys idx` (`per_pos2`) out of the shared unfold
accumulator (`orpi1`/`orpi2`) - but SmtCoq's clauses are sets, not multisets. Once the *first*
occurrence of a shared value is projected away (replaced in the accumulator by the target `Or`),
a *second* position sharing that same value finds nothing left to cancel against - `C.resolve`
tags the fold with its `_true` give-up sentinel there, discarding whatever else the fold still
needed. **Fix:** a new `first_occurrence_mask` helper flags, for a term list, which positions are
the *first* occurrence of their (`get_expr`-normalized) value; `per_pos1`/`per_pos2` now skip
generating any `eqp`/`orn` facts at all for a repeat occurrence, contributing nothing to that
fold - the first occurrence alone already establishes what's needed, so a repeat's own premise
(`pid`) simply goes unused, which is sound (using fewer of the available premises never makes a
derivation unsound, only using one *incorrectly* would). Verified zero regressions.

**Second follow-on fix (`findi/01`): `process_trivial`'s triviality checks were blind to shared
(`STerm`) terms.** With the duplicate-disjunct fix in place, `findi/01` progressed further but
still returned `false`. Traced (via `Verit_Checker_Trace`'s diverge-finder, extended with a
temporary `store_shared_terms` dump to inspect exactly what each `:named` term expanded to) to an
`equiv_pos2` axiom step whose own two named subterms - `@p_39` (`or (not grn_MR) (not (not
prt))`) and `@p_38` (`or (not grn_MR) prt`) - are the *same* formula once double-negation is
collapsed (`not (not prt))` and `prt` share a literal), even though neither name's own top-level
shape reveals this. This makes that step's own declared clause genuinely trivial (contains a
literal and its negation) - but `process_trivial`'s own triviality check
(`neg_mod_dneg_symm`/`eq_mod_dneg_symm`, used in the top-level "is this clause trivial" guard, in
`find_triv_lits`, and in `replace_res`'s partner search) compares raw `term` structure directly,
with no awareness of `STerm` (SmtCoq's reference to a separately-`:named`, shared subterm - see
`get_expr`). Comparing `STerm "p_38"` against `Not (STerm "p_39")` directly falls through to plain
OCaml structural equality (false, different strings) - neither name's *own* shape is a negation of
the other; only their fully-*dereferenced* content is. So the step was never recognized as
trivial, and participated in a downstream 3-premise `Res` fold as a "premise" that's actually a
disguised tautology - `C.resolve`'s single-pivot-per-fold merge found and canceled the accumulator
literal that happened to sort first, never reaching the *other* half of the tautology's own
complementary pair, tainting the fold with `_true` and discarding a premise's genuinely-needed
content - the same "checks out step-by-step, wrong final answer" signature as everywhere else in
this document. **Fix:** `neg_mod_dneg_symm`/`eq_mod_dneg_symm` themselves now dereference both
sides via `get_expr` first, before doing anything else - rather than adding separate
dereferencing wrappers used only at the three sites above, the two comparison functions were
changed directly, since a dedicated `_expr`-suffixed pair turned out to be unnecessary: every one
of `eq_mod_dneg_symm`'s other four call sites (`process_trans`'s reordering fold,
`process_simplify`'s `and`/`or`-collapses-to-`False`/`True` cases) already passes terms that were
dereferenced by their own caller beforehand, so dereferencing again there is a harmless no-op, not
a behavior change. This also fixes a latent gap for free: the two functions' own recursive
sub-term comparisons (`check_arg_lists`, for `And`/`Or`/etc. argument lists) previously compared
raw, non-dereferenced sub-terms even when the top level had been dereferenced by a caller - now
every level dereferences uniformly. The literals *returned*/removed from clauses elsewhere still
use the original, un-dereferenced terms (only the comparison itself dereferences, nothing about
what gets stored in the output certificate changes), so nothing downstream that matches against
the original certificate's own representation is affected. **Impact:** with both fixes, `findi/01`
and `findi/02` now return
`= true`. Verified against the full 439-file suite plus all 8 sanity tests, zero regressions.

### 3. `process_trivial`'s "recursive trivial clause" cascade wasn't tail-recursive

**Bug:** found while checking `trans/02` (a ~24k-line proof) for crashes with the two fixes above
applied — it compiled far longer than its size alone would suggest, then failed outright with
OCaml's `Error: Stack overflow.` (not a `Debug` exception - a genuine unbounded-looking native
stack blowup, the same failure mode documented earlier in this file for `process_cong`/
`process_trans`/etc. before their own tail-recursion fixes). Confirmed *not* pre-existing: the
unmodified baseline, given the same 900-second budget, neither crashed nor finished (it's simply a
slow file to begin with — see below) - so the crash was new. Confirmed *not* an infinite loop
either: re-run with the OS stack-size limit raised from the default 8MB to 1GB, it again neither
crashed nor finished within 900 seconds - consistent with a large but genuinely *bounded* recursion
depth, not runaway recursion.

**Root cause:** the "found a recursive trivial clause" branch of `process_tl` (`process_trivial`'s
inner per-elimination loop) makes a **non-tail** nested call to `process_tl` itself whenever the
step it's patching (`t3`) turns out to also need cascading elimination - it must fully resolve
that nested call (patching all of `t3`'s own downstream consumers, exactly as fix 2 above patches
this) *before* it can resume scanning for its own remaining targets, so the `let t', ... =
process_tl ... in process_tl ...` pattern keeps one native OCaml stack frame alive per level of
cascading. This was always non-tail-recursive, but the *previous* `weakened_ids` and
dangling-reference bugs (fixes 2 and its sibling above) meant many such cascades were silently
skipped or only partially processed rather than actually recursing to completion - once those bugs
were fixed and cascades started running *correctly*, a real proof with a long enough chain of
trivial clauses each depending on the next made this latent non-tail-recursion bite for the first
time. In other words: this session's own correctness fixes made *more*, previously-suppressed
recursion actually happen, and it happened to be deep enough here to overflow the stack.

**Fix:** rewrote `process_tl` as `process_tl_iter`, converting the implicit call-stack recursion
into an explicit task stack - since every level of cascading scans forward over the exact same
underlying certificate remainder (a nested call always continues from right where its caller left
off, and always fully drains before the caller resumes), the whole thing is really just one
forward walk that pushes a new task frame `([], c3, x3, notx3, t3, ids', new_res, new_pids)`
whenever a recursive trivial clause is found, and pops back to the enclosing task once the
innermost one's own `ids` (or the certificate itself) runs out - matching the same
accumulator-based tail-recursion pattern used throughout this file's earlier stack-overflow fixes,
just applied to an explicit stack of pending searches instead of a flat accumulator, since each
task carries its own pivot literals (`c1`/`x`/`notx`) and target id (`t1i`) alongside its own
accumulator.

**Impact:** `trans/02` no longer stack-overflows - re-run with the fix and the *default* 8MB stack,
it ran the full 900-second budget without crashing (matching the unmodified baseline's own
behavior under the same budget - see below for why it still doesn't finish in that time). Verified
zero regressions against the full 439-file `examples/regress` suite (re-run after this fix,
439/439) plus all 8 sanity tests.

### 4. `process_cong`'s congruence handlers folding the same underlying value more than once

**Bug (`subproof/01`):** already fixed as an incidental side effect of an earlier fix in this
session (most likely the `STerm`-dereferencing fix in `neg_mod_dneg_symm`/`eq_mod_dneg_symm`,
given `process_trivial` is on the path everything else feeds through) - confirmed by re-running it
directly (`= true`) with no further change needed. Not independently diagnosed further, since it
was already passing by the time this category was investigated.

**Bug (`subproof/02`):** returned `false`. Traced (via the same `Verit_Checker_Trace`
diverge-finder methodology, with a fix to the parsing script itself - a `WARNING: assuming the
following hypothesis` message can get interleaved mid-line with the trace's own output when both
land on the same file descriptor, breaking a naive line-based regex) to *two* separate instances
of the same underlying problem, both in `process_cong`, both variants of a pattern already fixed
once this session for `Or`-congruence's duplicate disjuncts (see `findi`'s write-up above) but not
yet applied to these other two call sites:

- **Same premise id, cited twice.** `process_cong`'s generic (non-`and`/`or`) congruence case -
  used for a `cong` step over an arbitrary function or predicate, building one `EqcoAST`/`EqcpAST`
  axiom fact plus a flat `Res` over all the premises - assumed every explicit premise contributes
  a genuinely distinct pivot. veriT/cvc5 don't guarantee this: found via a real `cong` step whose
  raw premise list was literally `(t51 t51)` - the *same* premise id, used for two different
  argument positions of a binary operator, because both positions happen to share the same
  underlying equality fact (e.g. proving `f(x, x) = f(a, a)` from a single `x = a`). The axiom
  fact's own declared clause can harmlessly list `Not peq` twice (SmtCoq dedups it to one literal
  once interned), but folding the *same premise's clause* into the outer `Res` twice is not
  harmless - the second fold finds nothing left in the accumulator to cancel against (the first
  fold already consumed it), tainting the result with `C._true` and discarding the real
  conclusion - the same failure mode documented repeatedly throughout this file.
- **Different premise ids, same underlying value.** The *And*-congruence handler
  (`resi1s`/`resi2s`, built via the `and_cong_prem_fact` helper) has the exact same vulnerability
  as `Or`-congruence's `per_pos1`/`per_pos2` (each position consumes its own `xk`/`yk` positively
  out of a shared `andn`-unfold accumulator - a set, not a multiset) but never received the
  `first_occurrence_mask`-based fix applied there earlier this session. Found via a real 25-ary
  `and`-congruence where several distinct premises (different ids, several separate `hole`-
  admitted `TRUST_THEORY_REWRITE` facts) each independently proved a different repeated subterm
  equal to `true` - four of the twenty-five positions ended up asserting the *same* value.

**Fix:** a new `dedup_prem_ids` helper (keeps only the first premise id for each distinct equality
value, comparing via the already-`get_expr`-dereferencing `eq_mod_dneg_symm`) replaces the flat
premise list in the generic congruence case. `resi1s`/`resi2s` gained the same
`first_occurrence_mask`-based skip already used by `per_pos1`/`per_pos2`, keyed on `xs`/`ys`
respectively (matching which side each one's own accumulator unfolds). Both fixes are narrowly
scoped to the flat, non-positional premise lists (`pids`, `resi1s`, `resi2s`) - `ptuples` itself is
left untouched everywhere, since `per_pos1`/`per_pos2`'s own indexing into it positionally would
break if it were shortened.

**Impact:** `subproof/02` now returns `= true`. Verified against the full 439-file suite plus all
8 sanity tests, zero regressions.

### `cong`, `trans`: a note on sheer file size

`cong/01` (a ~10k-line proof) no longer crashes with this session's fixes applied. `cong/02` and
`trans/01` (~75k and ~84k lines respectively) are large enough that `coqc` takes many minutes;
`cong/02` was confirmed to take over 400 seconds on *both* the fixed and the unmodified baseline
code (identical `timeout`-elapsed behavior either way, neither crashing nor finishing) — its
slowness is pre-existing and unrelated to anything changed this session, not a regression, and
wasn't fully checked to completion within this session's time budget; the same is true of
`trans/02` itself even after its stack-overflow fix above - both it and the unmodified baseline
need well over 900 seconds to actually finish. This class of large, genuinely slow files is a
separate, pre-existing performance characteristic (matching this document's own earlier
observation, from session 1, that most of the currently-shipped `sledgehammer-benchmarks` corpus
is comparatively short and doesn't exercise this) - not something addressed this session.

### Final state (session 3)

```
examples/regress:                       439 total, 439 True/OK, 0 False, 0 Error, 0 Timeout
examples/aletheTests/sanitychecktests:  test1-8 (cvc5 + veriT where applicable) all = true
```

Seven general `process_trivial` bugs fixed (`taut_protected`; the `weakened_ids` cross-elimination
scoping bug; the "recursive trivial clause" branch's dangling-reference bug; that same branch's
non-tail-recursion, rewritten as `process_tl_iter`'s explicit task stack; its `STerm`-blind
triviality checks, fixed by making `neg_mod_dneg_symm`/`eq_mod_dneg_symm` dereference their own
arguments via `get_expr`; the same cascade forcing an elimination onto a step that genuinely
isn't trivial, now given up on instead of crashed on; and `replace_res`'s partner search being
able to pick a partner that's itself about to be eliminated) plus four `process_cong` bugs
(reversed-premise orientation in `and`/`or`-congruence, via `and_cong_prem_fact` and the
`per_pos1`/`per_pos2` orientation checks; duplicate disjuncts within a single `Or`-congruence, via
`first_occurrence_mask`; the same duplicate-value vulnerability in `And`-congruence's
`resi1s`/`resi2s`, via the same helper; and a premise id cited twice in the generic
congruence-over-functions/predicates case, via the new `dedup_prem_ids`) — all eleven verified
against the full suite with zero regressions. Every one of the `get_clause`, `get_eq`, `findi`,
and `subproof` categories' crashes is fixed for its representative benchmarks, and `findi` and
`subproof`'s representative benchmarks now fully pass (`= true`); several benchmarks in the other
categories (and the untouched `cong`/`trans` categories' large files) have separate, deeper,
documented-but-unfixed `false`-result or sheer-file-size performance limitations that a future
session can pick up using the same `Verit_Checker_Trace` diverge-finder methodology used
throughout this document.

**Per-file status, `examples/aletheTests/QFUFTests`:**

| File | Status | Issue (if failing) |
|---|---|---|
| `findi/min/min.v` | Passes (`= true`) | — (hand-minimized repro for the orientation fix) |
| `findi/01` | Passes (`= true`) | Fixed: orientation crash, duplicate-disjunct fold, and `process_trivial`'s `STerm`-blind triviality check (see `neg_mod_dneg_symm`/`eq_mod_dneg_symm`) |
| `findi/02` | Passes (`= true`) | Fixed by the same three fixes as `/01` |
| `get_clause/01` | Runs, `= false` | Crash fixed (`taut_protected`). Remaining: `th_resolution` folding one useful premise with vacuous `not_simplify`/`tautology` ones that share no pivot — `C.resolve`'s strict fold silently discards the useful content |
| `get_clause/02` | Runs, `= false` | Same fix, same remaining issue as `/01` (confirmed via trace — identical shape) |
| `get_eq/01` | Runs, `= false` | Crash fixed (fix 5: give up gracefully instead of forcing an elimination, and don't pick a partner that's itself about to be eliminated). Remaining: same vacuous-premise `th_resolution` family as `get_clause` |
| `get_eq/02` | Runs, `= false` | Crash fixed (`weakened_ids` scoping fix). Remaining: same vacuous-premise `th_resolution` family as `get_clause` |
| `get_eq/03` | Runs, `= false` | Identical file to `/02` — same status |
| `subproof/01` | Passes (`= true`) | Fixed incidentally by an earlier session fix (likely `neg_mod_dneg_symm`'s `STerm`-dereferencing) |
| `subproof/02` | Passes (`= true`) | Fixed: two `process_cong` duplicate-value bugs (`dedup_prem_ids`, and `first_occurrence_mask` applied to `And`-congruence) |
| `cong/01` | Runs, `= false` | No longer crashes (benefits from the same `process_trivial`/`process_cong` fixes). Root cause of the `false` not diagnosed — ran out of time |
| `cong/02` | Not fully checked | ~75k-line proof; times out (400s+) on *both* fixed and baseline code — pre-existing slowness, not a regression, but never ran to completion this session |
| `trans/01` | Not actually tested | Never run to a real conclusion this session — a stray leftover process for it turned up mid-session and was killed without knowing its outcome |
| `trans/02` | Crash fixed, verdict unknown | Was stack-overflowing; fixed via the `process_tl_iter` tail-recursion rewrite. Confirmed no longer crashes (ran 900s clean under the default stack), but never finished compiling in the time given, so whether it ends in `true` or `false` is unknown |

Caveats: the "presumed same family" call for `get_eq/03` is inferred from file similarity, not
independently traced the way `get_clause`'s two files were (`findi/02` no longer needs this
caveat - it was independently re-run and confirmed `= true` after the `findi` fixes above) - and
`trans/01` genuinely wasn't verified at all.

---

## Session 4: the full QF_UF_Full experiment, resource-safety hardening, identifier fixes, and the `ite` type gap

Follow-on session, run against the *entire* real-world QF_UF benchmark suite (`examples/aletheTests/
QFUFTests/QF_UF_Full/`, 7503 `.smt2` files, 58GB with proofs) rather than curated samples - a much
larger and more representative corpus than anything used in prior sessions. New tooling
(`examples/aletheTests/QFUFTests/run_experiment.py`) was built to drive this: generate proofs,
generate SMTCoq `.v` checker files, run `coqc`, classify every failure down to its exact root
cause, and summarize. Two genuine `src/` bugs were found and fixed (a symbol-sanitization gap and
a filename-sanitization gap); a third, much larger one was found, root-caused, and documented but
deliberately left unfixed (a real feature gap, not a quick patch).

**Incident, fixed first:** an early, unbounded-parallelism run of this experiment (6 concurrent
cvc5/veriT/coqc processes, no memory ceiling) hung the machine badly enough to force a hard
reboot - a single veriT process had already been observed reaching 4.9GB RSS on one input file
before the crash. `run_experiment.py` now has three independent safety layers before doing
anything else: a hard per-process virtual-memory cap (`RLIMIT_AS`, `--mem-limit-mb`, default
3072/2048MB depending on invocation) via `preexec_fn` on every cvc5/veriT/coqc subprocess; a
background watchdog thread that kills the single highest-RSS such process if system-wide
available memory drops below a threshold (`--min-available-mb`); and a startup guard that refuses
to run at all if there isn't enough headroom for the configured `--workers`/`--mem-limit-mb`
combination. Default `--workers` was also dropped from 6 to 3. The watchdog was confirmed firing
correctly (and harmlessly) multiple times across real runs after this was added - killing one
runaway process each time rather than the whole system stalling.

### `run_experiment.py`: the experiment pipeline

For each `.smt2` file under a root directory: filters to `:status unsat` (only these have a
refutation to check), generates a cvc5 proof (`--dump-proofs --proof-format=alethe`) and a veriT
proof (`--proof-prune --proof-merge --proof-with-sharing --cnf-definitional --disable-ackermann
--input=smtlib2`) within a timeout, drops the benchmark if either solver fails/times out, writes
one `Verit_Checker`-invoking `.v` file per (benchmark, solver) pair, runs `coqc` on each with its
own timeout and memory cap, and classifies the result. Resumable: proof generation reuses any
already-present, non-empty `.pf` pair rather than regenerating, so an interrupted multi-hour run
(this happened twice - once from the memory incident above, once from ordinary session teardown)
picks back up instead of redoing completed work. Two output files: `Results.md` (aggregate counts
plus a root-cause-classified error breakdown) and `Individual_Results.md` (the full per-file
table, split out on request so a large run's raw per-file detail doesn't crowd out the summary).

**Per Instructions.md's "Run the Checker" step** ("Store all outputs in a textfile"), every
`coqc` invocation's full raw output is now saved to a `.log` file next to its `.v` file,
regardless of verdict - this is what made it possible to re-derive the fine-grained
classification below, and re-investigate the `ite` bug further down, without re-running `coqc`
across the whole corpus a second time.

### Fine-grained error classification (`classify_error`, `extract_pf_token`)

A first pass at this experiment showed the checker failing on the overwhelming majority of the
corpus (e.g. cvc5: 7/4179 `true`, 4172 `error`) - but a bare `ERROR` count says nothing about
*why*. `classify_error` (in `run_experiment.py`) turns each failure's raw `coqc` output into a
`(category, suggested_fix)` pair:

- **`VeritParser.Error`** (unsupported Alethe syntax) gets broken down to the *exact token* that
  failed to parse, not just "a parse error happened somewhere," via `extract_pf_token`. This
  needed an empirically-verified (not assumed) fact about what the reported position actually
  means: ocamllex/menhir read a token *before* the parser gets a chance to reject it, so by the
  time the exception is caught and printed, the lexer's cursor already sits one character *past*
  the end of the offending token - not at its start. Confirmed by hand-decoding a real failure:
  ```
  (step t2 (cl @p_5) :rule hole :args ("untranslated rewrite"))
                                       ^                     ^^
                                    col 38                 col 59 (reported position)
  ```
  The grammar's `argument` rule only accepts a single-word quoted `SYMBOL` (`DQUOTE SYMBOL
  DQUOTE`), so cvc5's own two-word `"untranslated rewrite"` justification string breaks it - the
  *second* word ("rewrite") is the unexpected token, and by the time that's detected the lexer has
  already consumed it, landing on the closing `"` right after. So `extract_pf_token` scans
  *backward* from `position - 1` to find where the token starts, not forward from `position`.
  This one empirical correction is what makes every `VeritParser.Error` category below
  attributable to a specific, fixable token instead of one undifferentiated bucket.
- **`Invalid character 'X' in identifier "..."`** is broken down per exact character `X` (taken
  directly from Coq's own error message).
- **`Stack overflow`**, **`VeritSyntax.Debug: <message>`** (digits normalized out so the same
  underlying bug's many instances collapse into one category), and a generic **`Other Coq error:
  <message>`** fallback round out the classification, so nothing vanishes into an undifferentiated
  "other."

### `QF_UF_Representative/`: curated 2-example-per-category benchmarks

Before spending effort on fixes, `QF_UF_Representative/` was populated with 2 small, verified,
real benchmarks per failure category (mirroring the pre-existing `get_clause`/`findi`/`get_eq`/
`subproof`/`cong`/`trans` layout from Session 3, which predates this session's fine-grained
classification and was independently re-verified rather than assumed still accurate - `findi` and
`subproof` turned out to be fully fixed already, `get_clause`/`get_eq` still `false` on an
unrelated open bug). All pre-existing `.v` wrapper files had a real, previously-unnoticed bug
fixed along the way: an off-by-one `Add Rec LoadPath` (one `../` short), meaning none of them had
actually been running - every representative example in the whole directory needed this fix
before it could even be used to verify anything.

New categories added, each mined from the corpus's saved `.log` files (no `coqc` re-runs needed)
and independently re-verified to reproduce their exact claimed category: `rewrite/` (cvc5's
`"untranslated rewrite"` string, 3827 files), `distinct/` (94 files), `and_intro/` (20 files, a
cvc5 rule this project hadn't previously catalogued), `let/` (veriT, 3909 files). The old
`parserError/` folder was retired - it turned out (once actually run, post-LoadPath-fix) to
already be exactly one `distinct` case and one `let` case of the same underlying file, predating
the token-level naming; its content wasn't reused for the new folders since a much smaller (416KB
vs. 75MB) genuine repro of the same `let` gap was available elsewhere in the corpus. Two
categories (stack overflow, 3 real instances; an OOM case, 1 instance) were root-caused and
documented in `otherSummary.md` with their exact corpus paths but deliberately *not* checked into
the repository - every real instance is 25MB-230MB, which would have been a new order of
magnitude for this directory's size (previous largest: ~8MB) for marginal benefit over
documenting the path. The OOM case was confirmed to be an artifact of this session's own
`--mem-limit-mb` safety cap, not a checker bug.

### Identifier fixes: two unrelated bugs behind the same error shape

`otherSummary.md`'s original table had three "Invalid character" rows (`.`, `-`, `$`) that looked
like one problem. They weren't. Checked directly against every real corpus instance (which
identifier each error names):

```
Invalid character 'X' in identifier "..."
                                      |
              +----------------------+----------------------+
              |                                              |
   starts with Smt_sort_/Smt_var_/CompDec_          otherwise (bare name)
              |                                              |
   genuine SMT-LIB symbol content                 the .v file's own Coq MODULE
   (e.g. "utt$8") concatenated into               name, derived by coqc straight
   a Coq identifier in                            from the .v file's basename -
   smtlib2_genConstr.ml                           nothing to do with any symbol
              |                                              |
        '$' only (76 files:                       '.' (368) and '-' (18):
        38 cvc5 + 38 veriT) -                      these particular benchmark
        0 '.'/'-' instances                        files just happen to have
        were ever this kind                        '.'/'-' in their own names
```

**Fix 1 (`src/smtlib2/smtlib2_genConstr.ml`):** a new `sanitize_ident`, applied at all three
places a raw SMT-LIB symbol gets concatenated into a Coq identifier (`declare_sort_from_name`'s
`Smt_sort_`/`CompDec_`, `declare_fun_from_name`'s `Smt_var_`). Every character outside
`[A-Za-z0-9]` - including a literal `_` already in the name - is escaped as `_x<hex>_`. Escaping
a pre-existing `_` too (not just the "special" characters) is what makes the mapping injective:
without it, `foo.bar` and a hypothetical literal symbol `foo_x2e_bar` could collide (the latter,
containing only letters/digits/underscores, would pass through unescaped and land on the exact
same output as the former's escaped form). `SmtMaps.add_btype`/`add_fun`'s own lookup keys are
left as the original, unsanitized symbol - only the string passed to `CoqInterface.mkId` changes,
since the map keys need to keep matching how the rest of the pipeline refers to the symbol.
Fixes the `$` category completely (verified: `QF_UF_Representative/invalid$/01` and `/02` both
now produce a genuine checker verdict instead of an error). Zero regressions across the full
439-file `examples/regress` suite and all 8 sanity tests.

**Fix 2 (`examples/aletheTests/QFUFTests/run_experiment.py`):** does *not* touch `.`/`-`, since
they're the unrelated module-name bug. First confirmed empirically (not assumed) that there's no
`coqc` flag to decouple a file's module name from its own filename: `-top`/`-topfile` don't
affect this specific check, and `-o`'s output basename is required to literally match the input's
- Coq really does derive the identifier straight from the physical file's own basename, with no
override. So the `.v` file itself has to be renamed. A new `sanitize_module_name` (`write_v_file`
now names the `.v` file through it) does the same "characters outside `[A-Za-z0-9_]` become `_`"
substitution - but *without* needing injectivity this time: each `.v` file defines exactly one
module used only by itself, so unlike the symbol-sanitizer above there's no shared namespace two
different names could collide inside, and a plain substitution is enough. Only the `.v` file's
own name changes; the `.smt2`/`.pf` files it references keep their original names (those are just
string arguments to `Verit_Checker`, not Coq identifiers, so they're unaffected by any of this).
`QF_UF_Representative/invalid./01`-`/02` and `invalid-/01`-`/02` had their `.v` files renamed to
match and re-verified: all four now get past the module-naming stage entirely.

**A new, different, previously-hidden bug surfaced once both identifier bugs stopped masking it**:
all four of `invalid.`/`invalid-`'s renamed examples now hit the same `Anomaly: Uncaught exception
Smtcoq_plugin.SmtForm.Make(Atom).NotWellTyped(_)` - see below. Not fixed, not part of what either
identifier fix was scoped to address, but too consistent (all four, same family) to be coincidence
- this is what led to the investigation in the next section once the user asked about it directly.

**Impact of both fixes together, on the real 7503-file corpus** (re-run end to end after both
fixes, `examples/aletheTests/QFUFTests/Results.md`): both "Invalid Coq identifier character"
categories disappeared from the classification entirely. `true` counts rose (cvc5: 7 -> 9; veriT:
34 -> 133) as files that used to error out on their own identifiers now get far enough to be
checked for real - some land on `true`, most land on some other, still-open category (see below).

### The `ite` type gap (`NotWellTyped` anomaly, 122 cvc5 + 122 veriT files, not fixed)

Investigated on request after both identifier fixes were in. The obvious first guess - that this
was somehow connected to the proof-file `distinct` parsing gap discussed above, since the sample
files' debug output named a variable that also appeared near a `distinct` assertion - turned out
to be a red herring, caught only by testing it directly rather than trusting the surface
resemblance. Two things proved it wrong: an isolated one-line reproduction of `(assume a0 (!
(distinct a b c) :named @p_1))` genuinely does fail with `VeritParser.Error` as expected, yet the
*real* failing file did not - and swapping in a **completely empty** `.pf` file for one of the
real failures reproduced the exact same `NotWellTyped` anomaly anyway. That last test is decisive:
if the proof file's own content is irrelevant to whether the crash happens, the bug cannot be in
proof-file parsing at all - it has to be in parsing the `.smt2` file itself, which runs first and,
here, apparently never even reaches the proof.

Bisected the real 798-line `.smt2` file by truncation (binary search: keep the first N lines plus
a trailing `(check-sat)`, see whether `coqc` still crashes) down to the exact line that introduces
the failure:
```
(assert (= y$s$205_op (ite y$s$204_op y$n1s7 y$n64s7)))
```
`y$n1s7`/`y$n64s7` are declared `utt$7` - an uninterpreted enum sort, not `Bool`. Root cause, in
`src/smtlib2/smtlib2_genConstr.ml`:
```ocaml
| "ite", _ -> Form (Form.get rf (Fapp (Fite, Array.of_list (List.map make_root l))))
```
This unconditionally builds `ite` as a *Boolean formula connective* (`Fite`, which requires all
three arguments to themselves be formulas), regardless of what type the branches actually are.
That's correct only when both branches are Boolean (e.g. `(ite c (= x y) (= a b))`) - here they're
enum-sorted terms, so the branch gets coerced into `Fatom` on a non-`Bool` atom, and the checker's
own `SmtForm.check` (correctly) rejects it: `Fatom ha -> if not (Atom.is_bool_type ha) then raise
NotWellTyped`. Confirmed the same shape independently in a second, unrelated file from the same
`2018-Goel-hwbench` family (`QF_UF_itc99_b13_ab_cti_max.smt2`, `(ite y$s$86_op y$n0s10 y$94)`,
`y$n0s10 : utt$10`) - not a one-off.

**Why this isn't a quick fix, and was deliberately left undone:** `src/trace/smtAtom.ml` has *no
term-level `ite` constructor at all* - no `mk_ite` alongside the existing `mk_bvextr`/`mk_select`/
`mk_store` (which handle other typed, non-Boolean term operations). This isn't a one-line dispatch
fix; SmtCoq's atom representation genuinely cannot express "if-then-else returning a non-Boolean
value" yet. A real fix would need: a new atom constructor in `smtAtom.ml` (returning the branches'
own type, mirroring how the existing typed constructors work); Coq-side checker support for
verifying that new atom kind; `smtlib2_genConstr.ml`'s `ite` dispatch changed to choose between
Boolean `Fite` and the new term-level constructor based on the branches' actual sort; and likely a
matching update to how `veritAst.ml`/`veritParser.mly` handle `ite` on the proof-file side, so
both sides of the pipeline stay consistent with each other. A genuine feature extension to the
checker's core term representation, not a sanitization-style mechanical fix like the two above -
scoped out but not attempted this session.

### Final state (session 4)

```
QF_UF_Full (examples/aletheTests/QFUFTests/Results.md), 7503 total .smt2 files, 4179 kept:
  cvc5:  TRUE 9    FALSE 0   ERROR 4170   TIMEOUT 0
  veriT: TRUE 133  FALSE 0   ERROR 4045   TIMEOUT 1

Error categories (post both identifier fixes):
  cvc5:  rewrite 3842, distinct 186, Anomaly (ite gap) 122, and_intro 20
  veriT: let 3909, Anomaly (ite gap) 122, distinct 7, bfun_elim 3,
         stack overflow 3, unclassified (OOM artifact) 1
```

Two genuine `src/` bugs fixed this session (`smtlib2_genConstr.ml`'s `sanitize_ident` for the `$`
identifier category; `run_experiment.py`'s `sanitize_module_name` for the `.`/`-` module-naming
category), both verified against the full 439-file `examples/regress` suite, all 8 sanity tests,
and the relevant `QF_UF_Representative` folders, zero regressions. One substantial gap (`ite` over
non-Boolean branches) root-caused, reproduced independently in two files, and documented in both
this file and `otherSummary.md`, but deliberately left unfixed pending a scoping decision - it
needs a new atom constructor and Coq-side checker support, not a mechanical patch. The remaining
`VeritParser.Error`-token categories (`rewrite`, `let`, `distinct`, `and_intro`, `bfun_elim`) and
the vacuous-premise `th_resolution` family from Session 3 remain open too, with suggested fixes
recorded per-category in `otherSummary.md`.

---

## Session 5: closing out most of `Results.md`'s error categories, in order of simplicity

Follow-on session, after the QF_UF corpus (`examples/aletheTests/QFUFTests/QF_UF_Full/`) was
physically moved into this checkout. Worked through `Results.md`'s error-category table roughly
in order of simplicity, implementing and verifying a fix for each before moving to the next.
**Net result:** `and_intro` and `distinct` (two of the largest cvc5-side categories, plus
`distinct`'s small veriT-side count) are fixed and verified; `bfun_elim`/`ite_intro` gained
real grammar/semantics support but the specific files behind them turned out to need the same
deeper fix as the `ite`-type-gap Anomaly category (still open); the stack-overflow category is
fixed outright (five more non-tail-recursive functions found, none previously touched by any
prior session's tail-recursion sweep); `let` and the `ite` type gap remain open, unattempted this
session beyond the new evidence tying `bfun_elim` to the latter. Two incidental, general
correctness bugs (unrelated to any specific category) were found and fixed along the way, plus a
non-determinism-adjacent Coq-identifier-collision bug. Every fix below was verified against the
full 439-file `examples/regress` suite and all 8 `sanitychecktests` (`= true` for cvc5 + veriT
where applicable) with zero regressions, in addition to its own category's representative
benchmark(s).

### `and_intro` (cvc5, 20 files) - fixed

**Bug:** cvc5's `and_intro` rule (`(cl (and p1 ... pn))` from n premises `(cl p1) ... (cl pn)`,
premise `k` proving conjunct `k`) had no grammar/semantic support at all - not even a lexer
keyword - so any proof using it failed with `VeritParser.Error`.

**Fix:** added the `and_intro` keyword (`ANDINTRO` token) and a new `process_and_intro` pass
(`veritAst.ml`, wired into `preprocess_certif` right after `process_notnot`, before anything else
needs to treat the certificate's rules generically). This rule turns out to be exactly the `andn`
axiom - `(and p1..pn) \/ not p1 \/ ... \/ not pn`, a tautology - with each `not pi` cancelled in
turn against premise `i`'s own singleton clause `[pi]`: the same axiom-plus-`Res`-fold idiom
`process_cong` already uses dozens of times in this file, just for a rule whose own conclusion
already *is* the axiom's head literal rather than being reached via a congruence step. The pass
dereferences the declared conclusion via `get_expr` (to see through a `:named`/`STerm` reference)
to recover the `And ps` shape, builds one `AndnAST` fact `And ps :: List.map (fun x -> Not x) ps`,
and resolves it against the (already-existing) premise ids directly.

**Impact:** verified against `QF_UF_Representative/and_intro/01` and `/02`, both `= true`
(previously `VeritParser.Error`).

### `distinct` (cvc5 186 + veriT 7 = 193 files) - fixed

**Bug:** `(distinct a b c ...)` had no grammar support (`LPAREN DIST terms=term* RPAREN` was
commented out in `veritParser.mly`, and the `term` AST type had no corresponding constructor at
all) - any occurrence, whether inside an `assume`d formula or a `cong` step, failed with
`VeritParser.Error`.

**Fix, and why it's not just a desugaring:** the obvious-looking fix - desugar `(distinct a b
c)` to `And [Not (Eq a b); Not (Eq a c); Not (Eq b c); ...]` at parse time, the same way n-ary
`+`/`-`/`*` are left-folded - is unsound here. SmtCoq already has a **native**, first-class
`distinct` representation used by the `.smt2`-file side (`smtlib2_genConstr.ml`'s `"distinct"`
case calls `Atom.mk_distinct`, an `NO_distinct` atom constructor - see `smtAtom.ml`) and an
existing checker step (`DistElim`, wired to the already-supported `distinct_elim` Alethe rule) that
depends on that native representation. Desugaring on the proof-file side to a hand-built `And`
tree would produce a *different*, non-hash-consing-identical term than whatever the `.smt2`-file
parser built for the same assertion, breaking `assume`-step term matching (the exact "checks out
step-by-step, wrong final answer" failure class documented throughout this file) rather than any
outright crash.

**Fix, actually applied:** a genuine `Dist of term list` constructor added to `term` (in both
`veritAst.ml` and `veritAst.mli`), parsed via the now-uncommented `LPAREN DIST ts=term* RPAREN
{ Dist ts }` grammar rule, and converted in `process_term_aux` via `Atom.mk_distinct` directly -
the exact same function the `.smt2`-side parser uses - so both sides converge on the identical
interned atom regardless of which one built it first. `-warn-error +a-3` (this project's build
flags) made the compiler enumerate every other place a `term` is matched exhaustively; each
needed a `Dist` case: `get_args_isfrms` (congruence argument listing, treated like `Ite`/`App` -
each argument checked for is-a-formula the same generic way, not hardcoded non-Boolean like
`Plus`/`Minus`/`Mult`, since `distinct` over a Boolean sort is legal SMT-LIB even if rare),
`string_of_term`, `head_term` (debug-only), and `store_shared_terms_t` (pass-through, mirroring
`App`'s own case in each).

**Two general, unrelated bugs found and fixed along the way** (both surfaced only because
`distinct`'s parser fix let real proofs reach much further into `process_cong` than before -
same "fixing one thing exposes the next" arc as every previous session in this document):

1. **`cong_find_implicit_args`'s premise equality lookup wasn't dereferencing `STerm`/`NTerm`.**
   Two separate sites (the "no implicit equalities" branch and the "at least one implicit
   equality" branch, both in `cong_find_implicit_args`) located a premise's equality literal via
   `List.find (fun y -> match get_expr y with Eq _ -> true | _ -> false) clause` - using
   `get_expr y` only for the *check*, but then binding/returning the raw, non-dereferenced `y`
   itself. Downstream code in the same function (`f`'s pattern match, `(pid, Eq (px, py)) ::
   p_ids_eqs_t`) requires the stored value to *literally* be an `Eq` node at the top level -
   whenever the premise's own clause literal happened to be wrapped in a `:named` reference
   (`NTerm`/`STerm`, extremely common - nearly every subterm in a real cvc5 proof gets one), the
   pattern silently failed to match anything, falling through to `cong_find_implicit_args.f:
   number of arguments don't match with premises` with no useful diagnostic. Root-caused by
   adding a temporary instrumented print at the failing wildcard case, dumping the actual
   `fxas`/`fyas`/`p_ids_eqs` shapes, and discovering `p_ids_eqs`'s stored term was a raw `NTerm`
   never dereferenced - not (as a first, incorrect hypothesis suggested) an argument-order bug in
   the `f` matching logic itself, which turned out to be correct all along. **Fix:** wrap the
   `List.find` result in `get_expr` before storing it, at both sites.
   - A *third*, structurally identical instance of the same bug (same file, same STerm-blindness
     pattern, different call site) was found immediately afterward while stress-testing
     `distinct/02`: the `Eq (Eq _, Eq _)` congruence-over-equality case's own single-implicit-
     premise lookup (`match get_cl p' cog with | Some (Eq (x, a) :: _) -> ... | _ -> raise (Debug
     "expecting premise of cong to be an equality")`) had the identical un-dereferenced-match
     defect. Fixed the same way: dereference the clause's head literal via `get_expr` before
     matching it against `Eq (x, a)`.
2. **`smtTrace.ml`'s `Hole`/`Forall_inst`/`Qf_lemma` Coq-identifier naming collided on repeated
   content.** Both mint a fresh Coq identifier as `"ass" ^ string_of_int (Hashtbl.hash concl)` (or
   `"app" ^ ...`) with no uniqueness handling at all - whenever two *different* admitted-hypothesis
   steps happen to admit the exact same clause/conclusion content (not even a hash collision -
   literally the same value hashes the same way every time), Coq rejects the second declaration
   with `ass<N> already exists`. Surfaced on `distinct/01` (a `SEQ`-family combinatorial benchmark
   with many structurally repeated `hole` facts) once the two dereferencing
   fixes above let it run far enough to reach this. **Fix:** a new module-level `fresh_ass_ctr`/
   `fresh_ass_suffix` monotonic counter (`smtTrace.ml`), appended to both names, guaranteeing
   uniqueness regardless of content collisions - deliberately a separate counter from `next_id`
   (which numbers certificate steps) to keep the two unrelated numbering schemes from being
   confused with each other.

**Impact:** `QF_UF_Representative/distinct/01` (`SEQ011_size3`, ~4.7k-line proof) now `= true`
end-to-end (previously `VeritParser.Error`, then successively `cong_find_implicit_args.f: number
of arguments don't match`, then `ass<N> already exists`, as each layer was fixed in turn - the
same "errors -> deeper errors -> wrong answers" arc as every prior session). `distinct/02`
(`SEQ009_size7`, ~84k-line proof, one of the largest files in this repo's test corpus) now gets
past every one of these bugs too, but doesn't finish within a 900-second budget either before or
after the fixes here - a pre-existing, undiagnosed performance characteristic of this specific
huge file (matching this document's own prior notes on `cong/02`/`trans/01`'s similar sheer-size
slowness), not a correctness issue and not something this session's fixes were expected to
address.

### `bfun_elim` / `ite_intro` (veriT, 3 + up to 64 files) - grammar fixed, but entangled with the open `ite`-type-gap Anomaly

**Fix applied:** both are veriT-internal preprocessing-elaboration rules (`bfun_elim`:
Boolean-function-argument elimination, rewriting `f(...,b,...)` to `ite(b, f(...,true,...),
f(...,false,...))`; `ite_intro`: `ite`-lifting) with no prior grammar support at all. Added
lexer keywords (`BFUNELIM`, `ITEINTRO`) and rule variants (`BfunElimAST`, `IteIntroAST`), both
compiled to `Hole` in `process_rule` - i.e. trusted, unverified admitted facts, exactly the same
established convention already used for `rare_rewrite`/`all_simplify` elsewhere in this file
(their own clause content already parses fine with existing grammar - `ite`, function
application, and equality were all already supported - so no new term-level machinery was
needed, unlike `distinct`).

**Why this doesn't close the category:** getting past `bfun_elim`'s own grammar gap on a real
corpus file (`2018-Goel-hwbench/QF_UF_h_b04_ab_reg_max_verit`) surfaced a second, unsupported
`ite_intro` step immediately afterward (fixed the same way) - and getting past *that* surfaced a
third, genuinely different failure: `process_term_aux`'s `App` case asserts every function
argument is first-order (`Form.Atom`)-typed, but this benchmark family (bit-vectors modeled as
tuples of individual-bit-Booleans plus opaque "word" sorts, per the `2018-Goel-hwbench` naming)
declares plain uninterpreted functions like `Concat_32_1_31 : Bool -> UTT31 -> UTT32` that take a
genuine Boolean-sorted argument directly - something the App case's assertion has never supported.
This is the *same* underlying architecture gap Session 4 already root-caused and left open for the
`ite`-over-non-Boolean-branches Anomaly: SmtCoq's Atom/Form split has no representation for "a
Boolean value used where a term is expected," in either direction (a term-typed `ite` branch, or a
term-position function argument). Rather than force a shallow patch onto one call site of a
gap that's already correctly scoped as a real feature addition, this file's remaining failure was
folded into the existing open `ite`-type-gap item rather than treated as newly fixed or newly
broken.

**Impact:** the grammar/`Hole`-trust additions are unconditionally kept (verified against the full
regression suite, zero regressions) since they're correct and get every *other*, non-entangled use
of these two rules further regardless of this one family's deeper issue; no representative folder
added for this pairing, since the only real corpus file tried is entangled with the open Anomaly
item and wouldn't demonstrate a clean pass either before or after.

### Stack overflow (veriT, documented as 3 large files in `otherSummary.md`) - fixed

**Bug:** five more non-tail-recursive functions, none previously touched by any prior session's
tail-recursion sweep (Session 1 fixed a first batch; Session 3 added `process_tl_iter`'s explicit
task stack for `process_trivial`'s cascade) - found by root-causing the known large-file repro
(`QF_UF_Full/non-incremental/QF_UF/eq_diamond/eq_diamond16_verit.pf`, 25MB, ~98.7k proof steps,
already documented as unresolved from Session 4) rather than by inspection alone, since a
~98.7k-step *flat* certificate (no subproofs at all) ruled out most previously-fixed call sites by
construction. Two diagnostic techniques made this tractable:
- **Running under a drastically reduced OS stack** (`ulimit -s 1024`, i.e. 1MB instead of the
  default 8MB) turns a slow-but-eventually-crashing repro into a fast one, since the *number of
  steps needed to exhaust the stack* shrinks proportionally - this took the full-file repro from
  "doesn't finish in 900+ seconds either way" (as documented in Session 4) down to crashing in
  well under a minute, making iteration practical.
- **Bracketing `preprocess_certif`'s own pipeline with a `Printf.eprintf` before each of its ~14
  stages** (temporary instrumentation, removed once the fix was confirmed) pinpointed which named
  pass was mid-execution when the crash hit, turning "some pass in this 5000-line file is
  non-tail-recursive" into a one-shot lookup rather than a repeat-the-whole-bisection-per-function
  hunt.

Found and fixed, **in the order the crash moved through them** as each was fixed in turn (every
one independently confirmed via the tiny-stack repro before moving to the next):

1. **`process_unused` (`veritAst.ml`)** - its inner `aux` was the classic
   `let (tlc, b) = aux tl in ... h :: tlc` shape (recurse first, cons after) - one stack frame per
   certificate step. Converted to a left-to-right, accumulator-based tail-recursive walk. One
   subtlety required care: the original had a `h :: [] -> (c, false)` base case that
   unconditionally *keeps* the certificate's own last/final step regardless of whether
   `step_used` would (correctly, but wrongly-consequentially) call it unused - nothing ever
   references the true final conclusion step, since nothing comes after it. The rewrite
   special-cases this exact situation (`h :: [] -> ...` in the new accumulator-based `aux` too)
   to preserve it - an easy invariant to lose sight of when "just" converting a fold to use an
   accumulator, since it's a small hard-coded exception rather than part of the fold's general
   shape.
2. **`hoist_nested_subproofs` (`veritAst.ml`, added in Session 1's `process_subproof`
   nested-subproof correctness fix, and evidently never covered by that session's own
   tail-recursion sweep since it postdates it)** - its final case was the equally classic
   `h :: hoist_nested_subproofs tl` shape. Converted to an accumulator-based walk; getting the
   final ordering right (hoisted-out nested subproofs must still precede their own former parent
   step, exactly as before) needed working out the right `List.rev_append`/cons composition by
   hand (documented inline) rather than a mechanical substitution, since the original's ordering
   came from `nested @ (parent :: recurse tl)` - a `@` on the *hoisted* list, not just a single
   cons.
3. **`process_certif` (`veritAst.ml`)** - the final AST-to-checker-step compilation pass, calling
   `mk_clause` for each step then `SmtTrace.link`ing it to its successor; originally
   `let t' = process_certif t in ... SmtTrace.link ...; res :: t'`, non-tail for the same reason
   as the others. Split into two tail-recursive passes: first, a forward accumulator walk calling
   `mk_clause` in the same left-to-right order the original's recursive descent produced (`
   mk_clause`'s side effects on `VeritSyntax`'s global tables are order-sensitive - a later
   step's `mk_clause` call can depend on an earlier one's - so this ordering had to be preserved
   exactly, unlike the *linking*); second, a separate pass linking each consecutive pair of
   results - safe to do in any order between *different* pairs (confirmed by reading `SmtTrace.
   link`'s own definition: `c1.next <- Some c2; c2.prev <- Some c1`, a purely local mutation on
   the two clauses given, no shared/global state), so this second pass's own direction/order
   doesn't need to match the original's unwind order at all.
4. **`SmtTrace.occur` (`smtTrace.ml`)** - not a flat-list walk like the previous three, but a DAG
   dependency walk (a `Res` step's `rc1`/`rc2`/`rtail` premises, or a `Same` step's target),
   whose native recursion depth follows the *dependency chain* length rather than simply the
   certificate's own length - for a long, mostly-linear resolution chain (this file's actual
   shape) those are effectively the same thing, and just as unboundedly deep. Rewritten as an
   explicit-worklist iterative walk using polymorphic-variant `` `Visit ``/`` `Finalize ``
   markers on a heap-allocated stack (a list) instead of the native call stack - the `` `Finalize
   ``  marker is what lets the "increment `used` only after every child has been visited" ordering
   survive the conversion to an explicit stack. Preserving `Same`'s own original semantics
   exactly - it recurses into its target *unconditionally*, with no `used`-based guard, unlike
   the `Res`/`Other` cases - needed explicit care to avoid silently changing behavior while
   converting.
5. **`CoqInterface.mkTrace` (`coqInterface.ml`)** - not walking SMTCoq's own certificate structure
   at all, but building the final Coq term (a `list step`, i.e. nested nested `cons` applications)
   handed to the kernel; `mkApp (ccons, [|step; st; mkTrace (s+1)|])` needs its own recursive call
   fully evaluated *before* `mkApp` can run (arguments evaluate before application), so this was
   non-tail for the same underlying reason as the OCaml-side passes despite looking different
   syntactically. Split into a tail-recursive `collect` pass (walking forward, advancing the
   mutable `r` ref and calling `step_to_coq` in that same forward order - preserving the original's
   side-effect ordering exactly, the one thing that had to survive the rewrite) that accumulates
   results in *reverse*, followed by `List.fold_left` (itself genuinely tail-recursive, unlike
   `List.fold_right`) over that reversed list to rebuild the exact same right-nested Coq term the
   original produced.

**A genuinely different, no-longer-fixable-in-`src/`-alone layer below all five of these:** even
after all five fixes, the full 98.7k-step file still overflowed the *default* 8MB OS stack - but
succeeded outright (`= true`, a genuine positive verification, not just "didn't crash") under `ulimit
-s unlimited`. This confirms the remaining depth lives entirely in **Coq's own kernel/VM**
(`cbv_vm`, called on the final, legitimately large-but-finite proof term) reducing/typechecking a
term whose own nesting depth is unavoidably proportional to the certificate's length, given the
representation choices SmtCoq's checker infrastructure already uses (a `cons`-list, not some
balanced/chunked structure) - not a bug in any of this project's own OCaml code, and not something
fixable by further tail-recursion conversions here. The standard, already-accepted mitigation for
this specific "genuinely deep but finite, not runaway" class of failure - already used elsewhere in
this project's own history for `trans/02` (Session 3) - is exactly what resolved it: run `coqc`
with a larger OS stack (`ulimit -s unlimited`, or another sufficiently large explicit value) than
the shell default.

**Impact:** verified end-to-end against the real, previously-fully-unresolved
`eq_diamond16_verit.pf` repro (25MB, ~98.7k steps): the certificate now checks successfully
(`= true`) under `ulimit -s unlimited`, and gets past every one of this session's own OCaml-side
fixes (confirmed individually, one crash-site at a time, via the tiny-stack diagnostic) even under
the *default* 8MB stack - only Coq's own kernel reduction needs the larger limit. Verified against
the full 439-file `examples/regress` suite and all 8 sanity tests throughout, zero regressions at
every step.

### Still open

- **`let` (veriT, 3909 files)** - not attempted this session. Needs real local-scope-binding
  semantics reusing the existing `STerm`/`NTerm` sharing machinery (`store_shared_terms`) rather
  than eager substitution, to avoid exponential blowup, plus correct shadowing behavior. The
  single largest remaining category by file count.
- **`ite` type gap / Anomaly (cvc5 + veriT, 122 each = 244 files, plus now also entangling
  `bfun_elim`/`ite_intro`'s own family - see above)** - not attempted this session. Root-caused in
  Session 4: SmtCoq's `smtAtom.ml` has no term-level (non-Boolean-returning) `ite` constructor,
  and (per this session's `bfun_elim` investigation) the same gap manifests symmetrically as
  "a function application can't take a Boolean-sorted argument" via `process_term_aux`'s `App`
  case. A real fix needs a new atom constructor mirroring the existing typed constructors
  (`mk_bvextr`/`mk_select`/`mk_store`), Coq-side checker support for verifying it, and consistent
  updates to `smtlib2_genConstr.ml`'s dispatch and `veritAst.ml`/`veritParser.mly`'s `ite`/`App`
  handling - a genuine core-representation feature addition, not a mechanical patch, same
  assessment as Session 4's.
- **Vacuous-premise `th_resolution` family (Session 3)** - still open, undisturbed this session.
- **"Unclassified error" (veriT, 1 file)** - not a checker bug: matches `otherSummary.md`'s
  already-documented `Fatal error: out of memory` case on `eq_diamond19_verit.pf` (230MB), an
  artifact of the experiment harness's own `--mem-limit-mb` safety cap, not something to fix in
  `src/`.

### Final state (session 5)

```
examples/regress:                       439 total, 439 True/OK, 0 False, 0 Error, 0 Timeout
examples/aletheTests/sanitychecktests:  test1-8 (cvc5 + veriT where applicable) all = true
QF_UF_Representative (spot-checked, all previously-passing folders re-verified, zero regressions):
  and_intro/01, and_intro/02:   = true (new this session)
  distinct/01:                  = true (new this session)
  distinct/02:                  gets past every bug fixed this session; still exceeds a 900s
                                 budget on sheer file size (~84k lines) alone, pre-existing and
                                 undiagnosed further, same class as cong/02 and trans/01
  findi/01, findi/02, subproof/01, subproof/02: still = true (unaffected, spot-checked)
```

Five `src/` fixes this session: `process_and_intro`
(`and_intro`), the `Dist` term constructor plus its `Atom.mk_distinct` wiring (`distinct`),
two `cong_find_implicit_args`/`get_cl`-site `STerm`-dereferencing fixes (found via `distinct`, but
general), `smtTrace.ml`'s `fresh_ass_ctr` identifier-collision fix (found via `distinct`, but
general), and five tail-recursion conversions across `veritAst.ml`/`smtTrace.ml`/`coqInterface.ml`
(the stack-overflow category) - plus `bfun_elim`/`ite_intro`'s grammar support, kept even though it
doesn't close its own category outright. `let` and the `ite` type gap remain the two substantial
open items, both already correctly scoped as real feature work rather than mechanical fixes.

---

## Session 6: solver version update, re-running the full corpus, and closing the `ite` type gap

Follow-on session. Solvers were updated to their then-latest releases (`cvc5 1.4.1`, `veriT
2026.05`, both newer than Session 5's), and `run_experiment.py` gained a `--cvc5-granularity`
flag so proofs could be regenerated with `--proof-granularity=dsl-rewrite` (matching the
project's own `Instructions.md`, which had already been updated to use it) instead of cvc5's
default `macro` granularity.

### Full `QF_UF_Full` re-run: `aci_simp`/`evaluate` replace `rewrite`, and the `rewrite` fix is reverted

Regenerating all 7503 benchmarks' proofs under `dsl-rewrite` changed cvc5's error profile
substantially: the old dominant category, `rewrite`/`"untranslated rewrite"` (fixed in Session 5),
disappeared entirely - cvc5 simply doesn't emit that coarse, macro-granularity shape anymore -
but was replaced by two **new** unsupported-token categories of comparable or larger size:
`'aci_simp'` (~3800 files) and `'evaluate'` (50-90 files, varying by run). Neither is parsed by
`veritParser.mly` yet. Since Session 5's `STRING`/`qstring` lexer fix (for the now-extinct
`"untranslated rewrite"` shape) was confirmed, by grepping the regenerated corpus, to no longer be
exercised by a single file, it was reverted (`veritLexer.mll`/`veritParser.mly`) rather than kept
as dead code - `and_intro`, `distinct`, `bfun_elim`/`ite_intro`, and the other Session 5 fixes were
all independently confirmed to still be needed and were kept.

veriT's own error profile was essentially unchanged by the solver/granularity update - `'let'`
still dominates (~3900 files), consistent with veriT's proof shape being independent of cvc5's
granularity flag.

### The `ite` type gap: closed

This is the "genuine core-representation feature addition" Session 4 root-caused and explicitly
left unattempted (`smtAtom.ml` has no term-level, non-Boolean-returning `ite` - only `smtForm.ml`'s
Boolean connective `Fite`), reproduced on `(ite p a b)` for a declared uninterpreted sort/array
element type. Closing it took four layered fixes, each found by testing against the real
`QF_UF_blocks.3.prop1_ab_reg_max` repro file (and a hand-built minimal one) directly rather than
reasoning in the abstract - every one of the first three errors below was hit, fixed, and only
*then* did the next one surface, the same "errors -> deeper errors" arc as every prior session.

**1. The representation itself.** Added a new `TO_ite` constructor to `terop` (the family
`TO_store` already belongs to) in `src/SMT_terms.v`'s `Module Atom`, with **four new, independently
Coq-checked proofs** (none could be skipped - `terop` going from one constructor to two breaks
every exhaustiveness-dependent proof about it): `reflect_top_eqb` (needed a 2-branch disjunctive
intro pattern instead of the old single-constructor one), a `check_aux_dec` case (decidability of
typing), a `check_aux_interp_aux_aux` case (well-typed implies the interpretation succeeds with a
value of the claimed type) and a `check_aux_interp_aux_contr_aux` case (ill-typed implies the
interpretation is the checker's own safe-default sentinel) - each one found and closed by compiling
against the real Coq error messages and hypothesis names (via a temporary `coqtop -l <partial-file>
Show.` harness - the fastest way to see *exactly* what names/shapes a half-written tactic script is
actually working with, rather than guessing blind) rather than reasoning about Coq's own
auto-generated naming in the abstract. Threaded through the OCaml side: `smtAtom.ml`/`.mli`
(hashing, equality, typing, reification, debug printing - about 10 call sites), `coqTerms.ml`/`.mli`
(the `Atom.TO_ite` registration), and matching `"ite"` dispatch added to both
`smtlib2_genConstr.ml` (the `.smt2`-file side) and `veritAst.ml` (the proof-file side) - each only
takes the new term-level path when both branches are already non-Boolean atoms of the same type and
the condition is itself a plain atom (true for every real occurrence found in the corpus - a
compound-formula condition on a non-Boolean `ite` is a rarer, still-open gap, same family as
`bfun_elim`'s). `src/array/Array_checker.v` needed three unrelated proof-script fixes (caught by
the compiler, not guessed) because `top` going from one constructor to two broke existing
exhaustiveness assumptions in `valid_check_roweq`'s and two `store_of_me`-adjacent proofs' own
`intros`/`case_eq` patterns.

**2. Congruence over `ite` itself - the Boolean-condition premise gap.** Getting past the
`NotWellTyped` crash exposed a new `VeritSyntax.Debug` failure: `mkCongr_aux: can't fetch premise
|| get_eq: atomic equality expected`. Root cause: `cong_find_implicit_args` (`veritAst.ml`), when
it finds an *implicit* (unchanged, no explicit premise given) congruence argument that's
Boolean-typed - exactly `ite`'s own condition, when unchanged across the congruence - synthesizes a
premise fact proving `Eq(p,p)` via the `Equn1AST`/`Equn2AST` (iff-style) derivation already used
elsewhere in the file for Boolean implicit arguments. That fact is sound, but `Eq(p,p)` for a
Boolean `p` always compiles (via `process_term_aux`'s own `Eq` case) to an `Fiff` form, never an
`Abop(BO_eq,_,_)` atom - so `veritSyntax.ml`'s `get_eq`-based congruence machinery, which requires
exactly that atom shape, could never consume it, regardless of how the fact was derived. (A first,
incorrect diagnosis assumed `get_args_isfrms`'s own "is this a formula" tag would catch this -
it doesn't: a *declared* Boolean symbol like `ite`'s condition comes back tagged "not a formula"
from `get_args_isfrms`, per `process_term_aux`'s own `Var` case, even though its `SmtBtype` is
genuinely `Tbool` - the real check needed is `Atom.type_of`, not that tag.) **Fix:** a new
`is_bool_valued` helper (checking `Atom.type_of` directly, mirroring `process_term_aux`'s own `Eq`
case's distinction) replaces the unreliable tag for this one decision; when the implicit argument
is genuinely Boolean-valued, `cong_find_implicit_args` (now taking a `~allow_none` flag, `true`
only for its "congruence over functions" caller, `false` - preserving the exact old behavior,
needed by `And`/`Or`-congruence's own sibling consumers of the same function's output - for
"congruence over predicates") tags the position `None` instead of synthesizing an unusable premise.
`None` is already natively supported by the Coq-side checker (`build_congr` in `Euf.v`: a `None`
position is accepted directly whenever the two arguments are already the same atom, no premise
needed at all) - `process_congr` (`veritSyntax.ml`) gained a matching fallback, reached only when no
explicit or synthesized premise is found (so it changes nothing for any pre-existing, working case),
that checks exactly this and emits `None` itself. `mkCongr_aux`/`mkCongrPred` also now *drop* (via
`List.filter_map`) rather than crash on any premise `get_eq` can't parse, since such a premise could
never have matched anything in `process_congr`'s own value-based search anyway - dropping it is
equivalent to it simply not being found, the same already-handled fallback case.

**3. `mkCongr_aux`/`mkCongrPred` had no `Atop` case at all.** A second, independent gap (not about
the Boolean-condition premise - about the top-level dispatch itself): both functions' pattern match
on the congruence's own atom shape covered `Abop`/`Auop`/`Aapp` but never `Atop` - any congruence
whose *own* result is `ite`/`store`-shaped (as opposed to one of `ite`'s *arguments* being
irrelevant here) hit `"...: not pred app"`/`"...: atoms aren't applications"`. Added the missing
case to both (mirroring the existing `Abop` case's shape, generalized to three arguments), plus a
matching `Atop` case in the Coq-side `check_congr`/`check_congr_pred` (`Euf.v`) - each with its own
new proof, following the file's own existing `uop`/`bop`/`op` case templates (the `top` case's own
proof needed `Atom.reflect_top_eqb`, not yet used anywhere in this file).

**4. `mkCongrPred` also had no `Anop` (`distinct`) case.** A *third*, unrelated gap the same real
file happened to exercise (a `cong` step over `distinct`, going through the generic
"congruence over predicates" path, `distinct`'s own result always being Boolean): `mkCongrPred`'s
match covered `Abop`/`Auop`/`Atop`/`Aapp` but never `Anop`. Added the missing case (OCaml, mirroring
`Aapp`'s variable-length-list handling) plus a matching Coq-side `check_congr_pred` case and its own
new proof, reasoning about `Atom.compute_interp`'s own recursive structure directly (an
accumulator-generalized induction on the `Forall2` hypothesis, closed by rewriting with the
induction hypothesis once the two sides' `let`-bound `t_interp` lookups are aligned) rather than via
any existing template in the file (nothing else in `Euf.v` interprets a variable-length-list
operator via anything other than plain function application).

**5. The model-printer's own universe mismatch.** Even with the checker itself fully sound, running
`Verit_Checker` still failed - this time with a Coq kernel universe error - while building the
*root interpretation* term (`Atom.interp_to_coq`/`smtCommands.ml`'s `interp_uf`, used to state the
SMT problem's own assertions as a concrete Coq proposition; unrelated to the checker's soundness
proof, but still required for `Verit_Checker` to run at all). First attempt: a plain
`Definition ite_ (A:Type) (b:bool) (x y:A):A := if b then x else y.`, applied via raw OCaml
`mkApp` to `SmtBtype.interp t_i t` for a declared sort - failed, because a plain (non-section,
non-`Polymorphic`) `Definition`'s own `Type`-quantified parameter gets a *fixed* universe level the
moment the file defining it finishes compiling, with no established relationship to whatever
higher, unrelated universe (e.g. one bundled inside a `typ_compdec` record) a later raw-OCaml-side
application might need. `Polymorphic Definition` was tried next and also failed - differently,
immediately, with "globalization of polymorphic reference would forget universes" - OCaml-side
`Register`/`Coqlib.lib_ref` lookup has no mechanism for supplying a fresh universe instance per use,
so a polymorphic constant can't be referenced this way at all. A `bool_rect`-based
hand-built term (reusing `bool`'s own eliminator, reasoning that an inductive type's own
eliminator is "generic over any sort" as a basic kernel property, no separate polymorphic
declaration needed) got further but hit the *exact same class* of error again - `bool_rect` itself,
once compiled into the standard library's own `.vo`, is just as fixed-universe as any other
`Definition`. **The actual fix:** define `Atom.ite_` *inside* `SMT_terms.v`'s own `Interp_Aux`
section (where `t_i` is already an ambient section variable, same scope `interp_top` itself uses),
taking `t` as a plain `Typ.type` value (not a `Type`) and computing `Typ.interp t_i t` *internally*
- exactly mirroring `interp_top`'s own `TO_ite` case's inline anonymous function, which Coq's
ordinary elaborator already type-checks successfully in place. The OCaml side now passes `t_i` and
`SmtBtype.to_coq t` (a plain, low-universe `Typ.type` *value*, not a precomputed `Type`) and lets
`ite_`'s own body - elaborated once, normally, by Coq itself when `SMT_terms.v` compiles - handle
the dependent result type, the same pattern every other `t_i`-dependent checker function already
relies on when called from OCaml (e.g. `Atom.check_aux` itself).

**Impact:** `examples/regress` (439/439) and all 8 sanity tests verified with zero regressions
after every fix above. The original repro, `QF_UF_blocks.3.prop1_ab_reg_max` - investigated,
root-caused, and explicitly left open across Sessions 4 and 5 - now returns `= true` on cvc5
end-to-end.

### Re-running the full corpus to measure the fix: three infrastructure problems found along the way

Re-running the full `QF_UF_Full` checker pass (4178 kept files) to get real before/after numbers
hit three unrelated infrastructure problems, each diagnosed and fixed/worked around before the
numbers could be trusted:

- **A stale `opam`-installed copy of SmtCoq** (dated Sep 7, predating this entire session's work)
  was shadowing the local build for a large fraction of files, causing ~1300 files to fail with
  `Compiled library ... makes inconsistent assumptions`. Fixed via `make install` (the project's
  own sanctioned sync step) - not a code bug, an environment artifact.
- **One pathologically oversized proof**: `NEQ046_size6`'s veriT proof is **3.1GB** (vs. 5.2MB for
  the same benchmark's cvc5 proof) - large enough to take down the whole `ProcessPoolExecutor`
  outright (not a graceful per-file timeout/OOM-classified failure) regardless of worker count.
  Excluded via `run_experiment.py --exclude`, matching this project's existing precedent for
  sheer-size outliers (`cong/02`, `trans/01`, `eq_diamond19`).
- `run_experiment.py` gained a `--cvc5-granularity` flag (see above).

### Two further, separate gaps the fix let the corpus reach (neither caused by this session's fix)

Of the original 245 `NotWellTyped` files (122 cvc5 + 123 veriT), 245 no longer hit that crash.
Where the remainder landed:

- **2 files, both solvers** (`QF_UF_Heap_ab_br_max`, `QF_UF_itc99_b12_ab_br_max`): now hit
  `smtlib2_genConstr.ml`'s generic application case's `assert false` (`Form _ -> assert false`,
  line ~445) - a declared function applied to a genuine Boolean-sorted argument. This is the exact
  same "Boolean value used where a term is expected" gap Session 4 root-caused for the `ite` type
  gap itself and Session 5 found symmetrically via `bfun_elim` - already correctly scoped as a real
  core-representation feature addition, not something this session's fix was expected to reach.
- **~8 files, veriT only**: a genuine SIGSEGV/SIGILL crash inside Coq's kernel VM, confirmed via
  `gdb` (`coq_pc=0x0` inside `coq_interprete`, called from `Vnorm.cbv_vm` via
  `SmtCommands.checker` - a malformed-bytecode-jump crash, not a stack-size issue: survives
  `ulimit -s unlimited` unchanged). cvc5's own proof for the same underlying problems passes fine,
  so this is specific to veriT's own proof shape - likely a further, undiagnosed congruence gap
  this session's fixes don't yet cover. Not investigated further this session.
- **51 files, veriT only** (a separate finding, not part of the original 245): the *exact same*
  class of universe error fixed for `Atom.ite_` above (`PArray.make` applied to `typ_compdec`,
  `Type@{...typ_compdec...}` not coercible to `Type@{PArray.make.u0}`), but at a different call
  site - `make_t_i`/`SmtBtype.interp_tbl` itself, triggered when a `Hole`-admitted fact's own
  declared type (built via `declare_new_variable`) involves an `ite`-shaped term. Confirmed, via a
  hand-built minimal reproduction, that a `Hole` admitting a *plain* Tindex equality (no `ite`)
  does not trigger it - this is specific to `ite`. Same root cause as the `Atom.ite_` fix, same
  fix shape would likely apply, but a different file/call site - not fixed this session.

### Final state (session 6)

```
examples/regress:                       439 total, 439 True/OK, 0 False, 0 Error, 0 Timeout
examples/aletheTests/sanitychecktests:  test1-8 (cvc5 + veriT where applicable) all = true
QF_UF_Full (examples/aletheTests/QFUFTests/Results.md), 7502 total .smt2 files (1 excluded,
see above), 4178 kept:
  cvc5:  TRUE 184  FALSE 4  ERROR 3946  TIMEOUT 44
  verit: TRUE 195  FALSE 0  ERROR 3980  TIMEOUT 3

NotWellTyped Anomaly (the ite type gap): 245 -> 0. Two of those 245 now hit the already-documented
bfun_elim-family gap; ~8 (veriT only) hit a new, undiagnosed VM crash; the rest pass or land in
unrelated, already-tracked categories (aci_simp/evaluate/let).
```

Eleven `src/`/Coq changes this session: the `TO_ite`/`Atom.ite_` representation (`SMT_terms.v`,
4 new proofs), the OCaml-side `ite` plumbing (`smtAtom.ml`/`.mli`, `coqTerms.ml`/`.mli`,
`smtlib2_genConstr.ml`, `veritAst.ml`), 3 `Array_checker.v` exhaustiveness-proof fixes, the
`cong_find_implicit_args`/`is_bool_valued`/`process_congr` Boolean-implicit-argument fix, the
`Atop` case added to `mkCongr_aux`/`mkCongrPred` plus `Euf.v`'s matching `check_congr`/
`check_congr_pred` cases and 2 new proofs, and the `Anop`/`distinct` case added to `mkCongrPred`
plus its own `Euf.v` case and proof - all verified against the full 439-file `examples/regress`
suite and all 8 sanity tests, zero regressions, in addition to the real-world repro itself. The
`bfun_elim`-family Boolean-argument gap and the `let` category remain open from prior sessions;
two new gaps (the veriT-only VM crash, the `make_t_i`-side universe error for `ite`-in-`Hole`) are
documented but not fixed.

---

## Session 7: `aci_simp` unit tests and bug fixes

Follow-on session, after `generate_acisimp_subproof` (`src/verit/veritAst.ml`) was expanded to 7
match arms covering the `aci_simp` rule's main shapes: `And/And`, `And/singleton`,
`singleton/And`, `Or/Or`, `Or/True`, `Or/singleton`, `singleton/Or`. Added
`examples/aletheTests/acisimp/` as a unit-test suite - one minimal `.smt2`/`.pf`/`.v` triple per
match arm variant (commutativity, idempotency, identity, and combinations), across
`testandand/`, `testandsingle/`, `testoror/`, `testorsingle/` (14 new tests, plus the
pre-existing `andand` test). Each asserts the negation of one `aci_simp` equivalence and resolves
it against the rule's own conclusion to derive the empty clause - the smallest proof that
exercises exactly one arm.

**Three bugs found and fixed** while building these tests, all via the same "checks out
step-by-step, wrong final answer" signature documented throughout this file, confirmed with
`Verit_Checker_Debug`:

1. **`Or xs, y` arm matched the wrong variable.** The per-element fold matched on the fixed
   target `y` instead of the per-iteration loop variable `x` (and tracked `seen` using `y` too),
   so the arm only worked when an element happened to already equal `y`; anything else raised
   `Debug`. Fixed by matching/tracking on `x`.
2. **`x, And xs` arm's final `Res` step omitted `andni`.** The `AndnAST` tautology step's own id
   wasn't included among the final resolution's premises, so the step's real computed clause
   collapsed to the checker's give-up sentinel instead of the declared conjunction. Fixed:
   `andni :: ids` instead of just `ids`.
3. **`y, Or xs` arm's `weakeni` could declare a duplicate literal.** `y :: uniq_xs` lists `y`
   twice when `y` is itself one of `xs`'s own disjuncts; the un-deduped repeat broke `C.resolve`'s
   sorted-merge fold downstream. Fixed: only prepend `y` when it isn't already in `uniq_xs`.

**Verified**: all 14 new unit tests plus the pre-existing `andand` test pass; the full 439-file
`examples/regress` suite and all 8 `sanitychecktests` unaffected throughout.

**Also found, not fixed (out of scope for unit testing)**: `generate_acisimp_subproof` never
recursively flattens a nested `And`/`Or` argument before its membership checks, so genuine
associativity (e.g. `(or (or a b) c)` vs `(or a b c)`) isn't covered - confirmed to be the
dominant cause of real `aci_simp`-rule failures in a sampled subset of the `QF_UF_Full` corpus,
and reproduced minimally and standalone at
[`examples/aletheTests/acisimp/testassoc_gap`](examples/aletheTests/acisimp/testassoc_gap) (a
known-failing demonstration, not part of the passing suite).

---

## Session 8: simplifying `veritAst.ml` - subsuming `process_simplify` cases into `generate_acisimp_subproof`

Follow-on session. `process_simplify`'s `AndsimpAST`/`OrsimpAST` handling had several hardcoded
sub-cases whose derivations are exactly what `generate_acisimp_subproof` (Session 7) already
builds for the same `And`/`And` or `Or`/`Or` shape - so those sub-cases now just call it instead
of repeating the derivation by hand.

**What**: replaced 5 hardcoded sub-cases with direct calls to `generate_acisimp_subproof`:
the `AndsimpAST` singleton catchall (`x_1 ^ ... ^ x_n <-> x_i`), `AndsimpAST`'s `And`/`And`
"RHS has all `True` removed" case, `AndsimpAST`'s `And`/`And` "RHS has all duplicates removed"
case, `OrsimpAST`'s `Or`/`Or` "RHS has all `False` removed" case, and `OrsimpAST`'s `Or`/`Or`
"RHS has all duplicates removed" case. Each is now just:
```ocaml
let a2b = generate_acisimp_subproof a2bi lhs rhs in
let b2a = generate_acisimp_subproof b2ai rhs lhs in
process_simplify_aux (List.rev_append (simplify_to_subproof i a2bi b2ai lhs rhs a2b b2a) acc) tl
```

**Why it's sound**: in each case, `process_simplify`'s own hardcoded `a2b`/`b2a` derivation for
that exact shape was already structurally identical to what `generate_acisimp_subproof`
independently builds for the same pattern - same `AndpAST`/`OrpAST`/`AndnAST`/`OrnAST` steps,
differing at most in the order premises are listed within a single `Res` fold, or in whether
`True`/`False`-elimination is staged across one `Res` step or two. Neither difference changes
soundness here: every premise in these particular folds supplies exactly one literal
complementary to exactly one not-yet-cancelled literal still in the accumulator, with no premise
duplicated or missing - the one condition (per this file's own long-documented `C.resolve`
failure class) under which fold order/staging *would* matter is a redundant premise with nothing
left to cancel, which isn't present in any of these 5 cases. Each substitution was verified
individually against the full suite before moving to the next, specifically to catch any case
where this reasoning didn't actually hold.

**Dead-code audit (requested, turned up nothing)**: `mk_cl`/`mk_step`/`mk_cert` looked like
unused exports at first (defined in `veritAst.ml`, declared in `veritAst.mli`, zero *qualified*
`VeritAst.mk_cl`-style call sites anywhere) - but a broader, unqualified grep across every file
in `src/verit/` found them in active use: `veritParser.mly`'s grammar actions call them
unqualified, since that file opens `VeritAst`. Reverted (kept as-is) once caught. No other
genuinely unused (zero-call-site, uncommented) function was found anywhere in `veritAst.ml`.

**Net effect**: `src/verit/veritAst.ml` went from 5812 to 5530 lines (-282 total, across all 8
substitutions - the original 5, the 2 `OrsimpAST` ones, and the `T^...^T<->T` case fixed and
converted below; the `mk_cl` investigation was a net no-op).

**Verified**: after each of the 5 substitutions individually, and once more at the end combined:
439/439 `examples/regress`, 8/8 `sanitychecktests` (cvc5 + veriT), 14/14
`examples/aletheTests/acisimp` - zero regressions throughout.

**Two more substitutions, prompted by the user asking about 4 specific candidate cases.** Of the
4, 2 were genuinely safe and applied the same way: `OrsimpAST`'s `x_1 v ... T ... v x_n <-> T`
case and its `F v ... v F <-> F` case, both now calling `generate_acisimp_subproof` exactly like
the 5 above. These are sound unconditionally: `Or xs, y`/`y, Or xs` build their derivation from
per-disjunct, zero-premise `OrpAST`/`OrnAST` tautology facts, so they need a proof of only the one
relevant disjunct (`y`) and don't care what else is in `xs` - for the `F v...v F` case the arm's
output is literally identical, step-for-step, to what was hand-written.

The other 2 candidates (the `AndsimpAST` analogues) are **not** safe to convert, for two different
reasons:
- `x_1 ^ ... F ... ^ x_n <-> F`: the needed direction would use `x, And xs`, which (unlike the
  `Or`-side arms) is not fully general - it only supplies proofs for `x` and/or `True`, so it has
  no way to discharge *other*, unrelated conjuncts that may also be in `xs`. The existing
  `Weaken`-based hand derivation is correct precisely because `Weaken` doesn't care what else is
  in the clause.
- `T ^ ... ^ T <-> T`: converting this would have hit a genuine latent bug in `x, And xs` itself:
  when `x = True` and `True` is also a member of `xs`, the arm put *both* the assumption and a
  synthetic `True` fact into `ids` even though they prove the same literal - but `andn_projs`
  dedups to a single `~True` disjunct, so one of the two premises has nothing left to cancel once
  the other is consumed, and `C.resolve`'s fold collapses that step to `C._true` (the same
  vacuous-premise failure class documented throughout this file). This bug was latent in the arm
  itself, not introduced by anything this session - and was already reachable through the real
  `AcisimpAST` rule processor (`generate_acisimp_subproof b2ai y x` at line ~5074) if cvc5 ever
  emitted an `aci_simp` step equating `True` with an `And` that itself contains `True`. Found and
  fixed (see below) rather than left latent.

**Verified** (these 2 additional substitutions): 439/439 `examples/regress`, 8/8
`sanitychecktests`, 14/14 `examples/aletheTests/acisimp` - zero regressions.

**The `x = True` bug, fixed (by the user directly), and the `T ^ ... ^ T <-> T` case converted
too.** The user added a guard to `x, And xs`: `if x = True then [], [asmpi] else ...`, short-
circuiting past the old double-counting branch whenever `x` is itself `True` and relying solely on
the assumption. This is exactly sufficient for the `T ^ ... ^ T <-> T` case above: that case's own
guard (`List.for_all ((=) True) xs`) means `xs`'s only unique element is `True`, so `andn_projs`
dedups to `[True]`, matching the fixed arm's `ids = [asmpi]` one-for-one - sound. Converted that
case to the same one-line `generate_acisimp_subproof` call as the others. Verified: 439/439
`examples/regress`, 8/8 `sanitychecktests`, 14/14 `examples/aletheTests/acisimp`, zero
regressions. Net count of `AndsimpAST`/`OrsimpAST` sub-cases now subsumed into
`generate_acisimp_subproof`: 8 of the original hand-written derivations.

**Merging the now-identical `AndsimpAST`/`OrsimpAST` arms into one each.** Once all 8 of the
substitutions above were in place, every one of their bodies was byte-for-byte identical
(`generate_acisimp_subproof` twice + `simplify_to_subproof`), prompted by the user noticing this
directly. The two rules needed different treatment:
- `AndsimpAST` already had an *unconditional* fallback arm (the singleton catchall,
  `[Eq ((And xs as lhs), x)] -> ...`) whose pattern - `x` binds to anything - already structurally
  subsumes the other 3 specifically-guarded arms, and whose body was already identical to theirs.
  So those 3 were simply dead code once their bodies matched the fallback's: deleted outright, a
  pure, zero-risk cleanup (the fallback's unused `xs` binder renamed to `_` since the shared body
  never read it).
- `OrsimpAST` had no such fallback - every arm was specifically guarded, falling through to
  `[Eq _] -> raise (Debug ...)` otherwise. Merged its 4 identical-body arms (`True`-general,
  `False`-all, `Or`/`Or` F-removed, `Or`/`Or` dup-removed) into one unconditional
  `[Eq ((Or _ as lhs), rhs)] -> ...` arm, keeping the one arm with a genuinely different body (the
  `x`/`~x`-contradiction-to-`True` case) separate and reordered ahead of it. This is a small,
  deliberate broadening - any `Or`-shaped equivalence that isn't the contradiction case now goes
  straight to `generate_acisimp_subproof`, which has its own internal `Debug`-raising fallback for
  shapes it can't handle - mirroring the design `AndsimpAST` already had, not a new risk.
- `exists_dup` (the helper both rules' "dup-removed" guards used) lost its last call sites in this
  merge; confirmed unreferenced anywhere else (`veritAst.mli`, every `.mly`/`.mll`) and deleted.

**Net effect**: `veritAst.ml` is now 5485 lines (down from 5812 at the start of this session).
Verified: 439/439 `examples/regress`, 8/8 `sanitychecktests`, 14/14
`examples/aletheTests/acisimp`, zero regressions.

**Other code-reuse opportunities (investigated, not pursued)**: the same "fold over unique
elements, build `AndpAST`/`OrpAST`+`Res` facts, then `AndnAST`/`OrnAST`+`Res` to recombine" idiom
recurs roughly 30 times across the rest of `process_simplify` (`EqsimpAST`, `ImpsimpAST`,
`ItesimpAST`, `BoolsimpAST`, `ConndefAST`, `EqualsimpAST`) and in `process_cong` - but those
operate over `Iff`/`Xor`/`Ite`/`Imp` connectives `generate_acisimp_subproof` doesn't model, or
over clause shapes that differ in ways that would need the same case-by-case structural
soundness argument made above, one at a time. Left for a future session rather than attempted
speculatively.

---

## Session 9: `src/trace/coqTerms.ml` - fixing the `Illegal application` (veriT, 51 files) category

Follow-on session. The user is handling `aci_simp`, `evaluate`, and `let` (the three largest
`Results.md` error categories) directly; this session's instruction was to investigate and fix
the *other*, smaller categories, deprioritizing anything caused by the experiment harness's own
memory cap rather than a real checker bug. Started with `Illegal application` (veriT only, 51
files) - the largest of the remaining, not-yet-attempted categories.

**Build-environment note (not a code bug, but cost real time):** the repo's `src/Makefile.conf`
had been silently regenerated, at some earlier point this session, by `coq_makefile` while the
wrong opam switch (`frocos23`, Coq 8.20.0) was active, hardcoding that switch's own `COQLIB` path
into a file this project's build unconditionally trusts. Every subsequent `make`, even after
switching to a correct-Coq-version switch, kept failing with version-mismatch errors pointing at
the *stale* switch's `.cmi` files. Fixed by deleting `src/Makefile.conf` (regenerated fresh by
`coq_makefile` on the next `make`) and switching to the `coq8.13` opam switch specifically (not
the other Coq-8.13.2-providing switch, `4.07.1` - that one's OCaml, 4.07.1, predates
`List.filter_map`, which Session 6's code already uses; `coq8.13`'s OCaml 4.11.1 has it). A few
stray tracked files (`src/Makefile`, `src/smtcoq_plugin.mlpack`) were accidentally deleted via an
overly broad clean of stale `.cmi`/`.cmx` build artifacts from the wrong-switch build and had to
be restored via `git checkout --`.

### Root cause: `PArray.make`/`set`/`type`'s cached universe instance can't be reused at a higher universe

**Bug:** `CoqTerms.gc`, used to build `carray`/`cmake`/`cset` (OCaml-side handles for Coq's
`PArray.array`/`PArray.make`/`PArray.set`, all genuinely universe-*polymorphic* - their `A : Type`
parameter can be instantiated at any universe), retrieves each one via
`UnivGen.constr_of_monomorphic_global`, wrapped in a `lazy`. `constr_of_monomorphic_global`
generates ONE concrete universe instance and `lazy` caches it forever (for the life of the OCaml
process, i.e. for the rest of that one `coqc` invocation) on first use - so whichever type
`cmake`/`cset`/`carray` happen to be applied to *first* within a given file permanently fixes
their shared universe variable's level. A *later* use at a genuinely higher, unrelated universe -
concretely: `make_t_i`/`SmtBtype.interp_tbl`'s own `CoqTerms.mkArray (Lazy.force ctyp_compdec, t)`
call, needing `A := typ_compdec` (a `Record`-bundled type, whose own sort is comparatively high:
`Type@{max(Set+1,CompDec.u0,typ_compdec.u0+1)}`) - then fails outright:
```
Error: Illegal application:
The term "@PArray.make" of type "forall A : Type, int -> A -> PArray.array A"
cannot be applied to the terms
 "typ_compdec" : "Type" ...
The 1st term has type "Type@{max(Set+1,CompDec.u0,typ_compdec.u0+1)}"
which should be coercible to "Type@{PArray.make.u0}".
```
This only bites on files where *some* earlier `PArray`-at-a-lower-universe construction (e.g. one
of the many `PArray.array int` encodings built while parsing the `.smt2` problem/proof) happens to
run before `make_t_i`'s own, higher-universe one - confirmed directly via temporary
`Printf.eprintf`-based tracing in `mkArray` (removed once the root cause was confirmed): the real
failing file showed ~30 `ty=int` constructions immediately preceding the crash, none of them at
`typ_compdec`.

**Why a merely-fresh universe variable isn't enough either.** A first fix attempt
(`UnivGen.fresh_global_instance` + `Global.push_context_set`, allocating a brand-new,
per-call-site `Level.t` instead of reusing the cached one) compiled but didn't actually fix
anything: the kernel's own type-checker (which is what ultimately validates
`Verit_Checker`'s constructed term) only ever *checks* existing universe constraints against the
global `UGraph` - it never *solves*/adds new ones. A fresh, otherwise-unconstrained level has no
known relation to `typ_compdec`'s level any more than the old cached one did, so the exact same
"should be coercible to" error persisted unchanged.

**Real fix:** run the application through Coq's *elaborator* instead (`Evarutil.new_global` +
`Typing.type_of`), which - unlike the kernel - does solve universe constraints via unification,
then harvest and `Global.push_context_set` the constraint it derives, so the kernel accepts the
term afterwards. New `CoqTerms.fresh_poly_gc`:
```ocaml
let fresh_poly_gc prefix constant =
  let gr = lazy (Coqlib.lib_ref (prefix ^ "." ^ constant)) in
  let cache = ref [] in
  fun (ty : CoqInterface.constr) ->
    match List.find_opt (fun (ty', _) -> CoqInterface.eq_constr ty ty') !cache with
    | Some (_, c) -> c
    | None ->
      let env = Global.env () in
      let sigma = Evd.from_env env in
      let (sigma, c) = Evarutil.new_global sigma (Lazy.force gr) in
      let c =
        if Vars.closed0 ty then
          let capp = EConstr.mkApp (c, [| EConstr.of_constr ty |]) in
          let (sigma, _) = Typing.type_of env sigma capp in
          Global.push_context_set ~strict:true (Evd.universe_context_set sigma);
          EConstr.to_constr sigma c
        else EConstr.to_constr sigma c
      in
      cache := (ty, c) :: !cache;
      c
```
`carray`/`cmake`/`cset` are now built via `fresh_poly_gc array_prefix` instead of plain `gc
array_prefix`, changing their type from `coqTerm` (`constr lazy_t`) to `constr -> constr` (taking
the type they're about to be instantiated at). The result is cached *per distinct `ty`* (not
globally like the old `lazy`, and not re-derived per array element either): the handful of
genuinely distinct types this is ever called at in practice (`int`, `typ_compdec`, `atom`,
`form`, `bool`, ...) each pay the one-time elaboration cost once, rather than once per
`PArray.set` fold step - `mkArray`'s own fold over a large array (t_atom/t_form, potentially
thousands of elements) calls `cset`/`cmake` once per element but, after the first, every call
hits the cache and costs nothing beyond a short linear scan + `eq_constr`.

**The `Vars.closed0 ty` guard.** A handful of `carray` call sites in `smtCommands.ml` apply it
to a term containing a *free local (Rel) variable* - e.g. `mklApp_fresh carray [|mklApp ctval
[|v 1 (* t_i *)|]|]`, used purely to state `t_func`'s *declared type* inside a `mkLetIn`, where
`v 1` refers to the enclosing `let`'s own, not-yet-substituted `t_i` binding. Running the
elaborator against `Global.env ()` (which has no local binders at all) on such a term fails with
`Error: The reference 1 is free` - confirmed directly: the very first version of this fix,
without the guard, broke exactly this way on the real repro file. Since there's no way to supply
a correct local Rel-context for an OCaml-side, not-yet-assembled `mkLetIn` nest, and this project
has no existing machinery to track one, these calls instead fall back to a plain,
unification-free fresh instance (same as the "doesn't actually fix anything" first attempt above)
- strictly no worse than this exact call shape's own pre-fix behavior, and not something any real
corpus file's crash was ever actually traced to.

**`mklApp_fresh` (`src/trace/smtMisc.ml`):** a new sibling to `mklApp`, for exactly this
`constr -> constr`-typed calling convention (`mklApp_fresh f args = CoqInterface.mkApp (f
args.(0), args)` - `args.(0)` is always the type argument at every real call site). Replaces
`mklApp carray`/`mklApp cmake`/`mklApp cset` throughout `src/trace/coqTerms.ml` (`mkArray`),
`src/trace/smtCommands.ml` (~44 sites), and `src/zchaff/zchaff.ml` (5 sites) - no other call
sites needed touching (`src/trace/smtAtom.ml`'s `Op.interp_tbl`/`make_t_func` build `mkArray`'s
`ty` argument directly via `Lazy.force`/a concrete `t_i` value already, never going through
`mklApp`/`mklApp_fresh` themselves).

**Impact.** Verified directly against the real corpus repro
(`QF_UF_Full/.../2018-Goel-hwbench/QF_UF_needham_4_prop2_ab_reg_max_verit`, confirmed to hit this
exact `Illegal application` error before the fix): now checks and returns `= true`. Batch-tested
against all 51 files in the `Illegal application` category: **15 now check cleanly (`= true`)**;
the remaining 36 (31 immediately, plus 1 more that turned a `Stack overflow` into the same crash
once given `ulimit -s unlimited`, confirmed to be the *same* issue manifesting differently under
a small stack rather than a distinct bug, plus 5 more surfacing yet other, further-downstream
errors) now hit a **different**, already-independently-documented, unrelated bug from Session 6:
a genuine SIGSEGV/SIGILL crash inside Coq's kernel VM (`coq_pc=0x0` in `coq_interprete`, confirmed
via `gdb` in that session) specific to veriT's own proof shape, surviving `ulimit -s unlimited`
unchanged - i.e. not a stack-size issue. Session 6 had estimated this VM-crash category at "~8
files" from a small sample; with this session's fix removing the `Illegal application` crash that
was masking most of them, the real count is apparently much higher (at least 31-32 of these same
51 files) - the VM-crash bug itself remains unfixed and undiagnosed beyond Session 6's `gdb`
finding, now known to be substantially larger in scope than previously thought. Of the remaining 5
files, 3 hit `Anomaly "Uncaught exception Not_found."`, 1 hits `Anomaly "Returned a functional
value in type bool"` - both new, uninvestigated further this session - and all were previously
invisible, masked by the `Illegal application` crash happening first.

Verified against the full three-suite regression battery with zero regressions: `examples/regress`
(439/439), `examples/aletheTests/sanitychecktests` (8/8, cvc5 + veriT), and
`examples/aletheTests/acisimp` (14/14).

**Net count on `Illegal application`:** 51 → 0 (every file in the category now either passes
outright or has progressed to a different, already-tracked-separately failure mode). 15 files
newly pass end-to-end; the rest expose pre-existing, independent gaps (the Session-6 VM crash,
now confirmed much larger in scope; plus two new, small, uninvestigated `Anomaly` categories) left
open for a future session.

### The remaining smaller categories: mostly the same VM-crash family, or not real bugs

Continued down `Results.md`'s category list (excluding `aci_simp`, `evaluate`, and `let`, which
the user is handling directly). Findings, each confirmed against the live corpus rather than
`QF_UF_Full`'s own `.log` files (which turned out to be stale, un-synced leftovers from several
different runs across sessions - one "Unclassified error" sample, checked directly, actually
printed `= true` with just a `WARNING: assuming...` line `classify_error`'s regex doesn't
recognize as non-error, i.e. a false positive in the stale log, not a real failure at all):

- **`Other Coq error: Verit.import_trace: preprocessing certificate` (veriT, 10 in `Results.md`'s
  snapshot).** Re-checked a sample of real corpus files hitting this message directly: every
  cvc5-adjacent instance is `aci_simp`-related (`generate_acisimp_subproof: acisimp equivalence
  between two ors/ands such that...`) - out of scope, the user's own area this session. The
  veriT-side instances (the `2018-Goel-hwbench` family: `QF_UF_cache_coherence_three`,
  `QF_UF_h_Rrobin`, `QF_UF_h_TicTacToe`, `QF_UF_h_b04`, `QF_UF_h_Vlunc`, `QF_UF_itc99_b13`,
  `QF_UF_h_Arbiter`, ...) all hit the exact same `assert false` in `process_term_aux`'s `App`
  case (`veritAst.ml`, the proof-file-side congruence/application-term builder): a declared
  function applied to a genuinely Boolean-sorted argument. This is the *same* architecture gap
  Session 4 root-caused for the `ite`-over-non-Boolean-branches Anomaly and Session 5 found
  symmetrically via `bfun_elim` on the `.smt2`-parsing side (`smtlib2_genConstr.ml`'s own,
  separate `assert false`/`Form _ -> assert false` for the same underlying "Boolean value used
  where a term is expected" limitation) - both already correctly scoped as a genuine
  core-representation feature addition (a new atom constructor, Coq-side checker support, and
  consistent updates on both sides of the pipeline), not a quick patch. Not reattempted here;
  noted as a *third* call site of the same already-deferred gap, this time on the proof-file side.

- **The `Anomaly`/`Not_found`/SIGSEGV/SIGILL/some-`Stack overflow` cases are the same single,
  already-documented (Session 6) veriT-only kernel-VM crash, just manifesting differently run to
  run.** Confirmed directly: re-running one `2018-Goel-hwbench` file that crashed with `Anomaly
  "Uncaught exception Not_found."` under plain `coqc` instead *dumped core* (the Session-6-documented
  SIGSEGV) when run with `-bt`/`OCAMLRUNPARAM=b`, and succeeded with a (meaningless, since the
  underlying computation was corrupted) `= false` on a different file under the same flag swap -
  i.e. the exact same underlying memory-corruption-shaped bug surfaces as a SIGSEGV, a SIGILL, an
  `Uncaught exception Not_found.` anomaly, an `Anomaly "Returned a functional value in type
  bool"`, or (when the corruption happens to not touch anything load-bearing) nothing at all,
  depending on incidental process/memory-layout differences between runs - not four or five
  separate new bugs, one bug with several faces. This also means Session 6's "~8 files" estimate
  for this crash's scope was based on too small a sample: this session's own batch-check of the
  (unrelated, now-fixed) `Illegal application` category's 51 files alone turned up at least 31-32
  more instances of it once the `Illegal application` crash stopped masking them. Genuinely fixing
  this would need the same kind of deep, `gdb`-level investigation into Coq's own bytecode VM
  (`coq_interprete`/`Vnorm.cbv_vm`) that Session 6 already started and didn't finish - out of scope
  for a quick fix, and not reattempted here.

- **`Alethe proof syntax not supported by parser (VeritParser.Error, token not extracted)`
  (veriT, 2 in `Results.md`'s snapshot) - not a parser gap at all.** Found both exact files
  (`QG-classification/qg7/iso_icl_nogen_sk007_verit`, `NEQ/NEQ031_size10_verit`) by running
  `run_experiment.py`'s own `classify_error`/`extract_pf_token` against the real corpus logs
  directly (stubbing out its `psutil` import, which isn't installed in this environment and isn't
  needed for this). Both report the parse failure at "Line 1 Position 1" because their `.pf`
  proof files are **literally empty** (`wc -l` = 0) - veriT produced no proof at all for these two
  benchmarks. Nothing to fix in `veritParser.mly`/`veritAst.ml`; this is a proof-generation/harness
  gap (an empty `.pf` slipping past whatever check is meant to drop a benchmark when a solver
  fails), not a checker bug.

No `src/` changes from this part of the investigation - the `Illegal application` fix earlier in
this session is this session's only code change. Everything else investigated either traces back
to the same already-deferred `ite`/Boolean-argument gap, the same already-documented VM crash (now
known to be much larger in scope), `aci_simp` (out of scope), or isn't a real bug at all.

---

## Session 10: completing the Coq-side correctness proof for the `tautology` rule

Follow-on session. The `tautology` Alethe rule (Rule 8 in `aletheSpec.pdf`: from a premise
clause containing some literal `l_k` and its complement `l_m` - modulo double negation - derive
`⊤`, with no further condition on the rest of the premise's literals) already had its OCaml-side
support (`SmtCertif.rule`'s `Tautology` constructor, `VeritSyntax.mk_clause`'s `Taut` case) and a
Coq-side checker (`check_Tautology` in `src/cnf/Cnf.v`), but its soundness proof
(`valid_check_Tautology`) was left as a bare `admit`/`Admitted`. Completing it surfaced two
genuine, independent bugs that had to be fixed first - this area had apparently never been
test-compiled end-to-end before.

**Bug 1: `check_Tautology` itself was unsound.** Its definition matched on `Ttrue`:
```coq
Definition check_Tautology pos l :=
  match S.get s pos, get_hash (Lit.blit l) with
  | xs, Ttrue => if check_Tautology_aux xs then l::nil else C._true
  end.
```
`Ttrue` is not a constructor of `form` (the real one is `Ftrue`) - so Coq parsed it as an ordinary
pattern *variable*, matching any value and silently discarding what `l`'s underlying form actually
was. The checker would therefore accept concluding `l::nil` for *any* literal `l` whatsoever, as
long as the cited premise clause happened to contain a complementary pair - regardless of whether
`l` really denoted the constant `true`. Per the spec, the rule's conclusion must always literally
be `⊤`. **Fix:** match on the real constructor `Ftrue`, and also guard on `Lit.is_pos l` (mirroring
the exact style `check_BuildDef`/`check_ImmBuildDef` already use elsewhere in this file for "does
this literal's own polarity make the derived fact actually true" checks):
```coq
Definition check_Tautology pos l :=
  match get_hash (Lit.blit l) with
  | Ftrue =>
    if Lit.is_pos l then
      if check_Tautology_aux (S.get s pos) then l::nil else C._true
    else C._true
  | _ => C._true
  end.
```

**The proof**, completed following the same `case_eq .. ; auto using C.interp_true` pattern as
`valid_check_BuildDef`'s own proof in the same file - case on the literal's underlying form (every
branch but `Ftrue` trivially closes via `C._true`), then on `Lit.is_pos l`, then on
`check_Tautology_aux`'s result; only the genuine `l::nil` case remains, closed via `rho_interp`
(since `interp_aux Ftrue` is unconditionally `true`):
```coq
Lemma valid_check_Tautology : forall pos l, C.valid rho (check_Tautology pos l).
Proof.
  unfold check_Tautology, C.valid; intros pos l.
  case_eq (t_form.[Lit.blit l]); intros; auto using C.interp_true.
  case_eq (Lit.is_pos l); intros Heq; auto using C.interp_true.
  case_eq (check_Tautology_aux (S.get s pos)); intros Haux; auto using C.interp_true.
  simpl; unfold Lit.interp at 1; rewrite Heq; unfold Var.interp; rewrite rho_interp, H; auto.
Qed.
```

**Bug 2 (uncovered by fixing Bug 1): a genuine argument-count/order mismatch in `src/Trace.v`'s
step dispatcher.** Once `check_Tautology` legitimately referenced `t_form` (not just a dead
reference past the unbound-variable bug above), its real post-section signature became
`check_Tautology : array form -> S.t -> int -> int -> C.t` (confirmed directly via `Print
check_Tautology`) - `t_form` first, then `s`, matching the order the two were declared as section
`Variable`s. But `Trace.v`'s dispatcher called it as `check_Tautology s cid l` (3 args, omitting
`t_form` entirely), which doesn't type-check (`s : S.t` where an `array form` is expected) - a
break that had been sitting there uncaught precisely because `valid_check_Tautology`'s own
`Admitted` status meant nothing had forced a full, successful rebuild of this path since the rule
was added. **Fix:** pass `t_form` explicitly, matching how every sibling case in the same
dispatcher already does (e.g. `check_ImmBuildDef t_form s cid`):
```coq
| Tautology pos cid l => S.set_clause s pos (check_Tautology t_form s cid l)
```

**Impact:** full project rebuild (`make`) now succeeds end-to-end with zero `admit`s/axioms on this
path. Verified against `examples/aletheTests/misctests/testtaut.pf` (a real, minimal
`:rule tautology` proof - `(or true (not true))` combined with `(not true)` via `tautology` then
`resolution` to the empty clause) directly: `= true`. Also verified zero regressions across the
full 439-file `examples/regress` suite, all 8 `sanitychecktests` (cvc5 + veriT), and all 14
`examples/aletheTests/acisimp` tests.

## Session 11: moving the branch from Coq 8.13 to Rocq 9.3.1

`upstream/main` (5360843) was merged into this branch (merge-base 7ce6bf4f). The branch now needs
Rocq >= 9.0 (tested with 9.3.1), dune and Menhir, and no longer builds on Coq 8.13. Paths quoted in
the sessions above are the old ones; the current layout is:

| Before | Now |
|---|---|
| `src/trace/*.ml` | `src/common/*.ml` (`CoqInterface` is now `RocqInterface`) |
| `src/verit/verit{Syntax,Parser,Lexer}` | `src/verit/{syntax.ml,parser.mly,lexer.mll}`, parser built with Menhir |
| `src/Trace.v` | `theories/checker/MainChecker.v` |
| `src/SMT_terms.v`, `src/State.v` | `theories/checker/fol/{Terms,State}.v` |
| `src/cnf`, `src/euf`, `src/spl`, ... | `theories/checker/small-checkers/` |
| `src/Tactics.v` | `theories/tactics/Tactics.v` |
| `src/Misc.v`, `src/PArray/PArray.v` | `theories/utils/` |
| `src/_CoqProject`, `src/Makefile.local` | dune files |

**Building and testing.** `make` builds everything into `_build/`, including a complete copy of the
library and plugin in `_build/install`. `make install` copies it to the opam switch; it is needed
to use SMTCoq from outside the build tree (e.g. `rocq c file.v` by hand), but not for the
regressions, which read `_build/install` directly. This replaces the old situation where `make`
alone could leave a stale plugin in the switch.

**Changes in behaviour**
- `Verit_Checker` still prints `= true` or `= false`, but `= false` is now also an error, so a
  rejected certificate makes the compilation fail.
- The LFSC checker, `cvc4` and `abduce` tactics, which this branch had dropped, are back, since
  upstream keeps them. `src/lfsc` has its own `syntax.ml` with integer ids.

**Fix: `SmtAtom` on open types.** Types containing de Bruijn placeholders (`Rel 0`) made the
tactics fail (`Invalid Rel 0` on 9.3.1, "The reference 0 is free" on 8.13). The closedness test
now accepts the placeholder.

**Fix: array operations evaluated proofs.** SMTCoq's arrays are AVL maps, and
`IntOrderedType.compare` (`theories/utils/PArray.v`) contained a transparent proof in its `GT`
case. The VM is strict, so it evaluated that proof at every "greater than" comparison; building the
tables dominated checking time, and 9.3.1 made it about 1.7 times slower than 8.13. The proof is
now sealed with `abstract`. On one QF_UF benchmark (`QF_UF_train-gate.3.prop1_ab_reg_max`, cvc5)
the VM part of the check takes 4.4s on 8.13, 8.0s on 9.3.1 without the fix and 0.5s with it.

**Known gaps (none introduced by the port)**
- `valid_check_DistElim` in `theories/checker/small-checkers/spl/Operators.v` is `Admitted`, as it
  was on 8.13, so `Euf_Checker.checker_correct` depends on it.
- `make test` (unit tests) fails: 11 `verit_vernac` files use old proof formats the Alethe parser
  rejects (same 11 on 8.13), and `verit_tactics.v`/`lfsc_tactics.v` fail on some goals with
  veriT 2026.05, cvc5 1.4.1 and CVC4 1.6 (so does unmodified upstream with these solvers).
- `examples/thesis-exp` was not ported: its files contain absolute paths to other checkouts.
- `Checker_Ext` does not handle `Tautology` and `DistElim`, and `extraction/` still uses the old
  module names.

**Results on 9.3.1**
- `examples/regress`: 439/439 pass.
- `examples/aletheTests`: 49 `true`, 3 files without a verdict that compile, 103 errors, 2 timeouts
  (40s limit). No file that passed on 8.13 fails; nearly all errors are missing hard-coded paths.
- QF_UF: 477 of the 8362 (benchmark, solver) pairs were re-checked: all 407 that had a `true` or
  `false` verdict on 8.13, plus 70 of the errors. All 402 `true` are still `true`, 4 of the 5
  `false` are still `false`, and the 70 errors are still errors. The fifth `false`
  (`QF_UF_h_traffic_light_example_ab_reg_max`, veriT) now crashes the VM, and does the same with
  this branch's last 8.13 commit. The other ~7900 pairs, which had no verdict on 8.13, have not
  been re-run; some timeouts may now pass thanks to the array fix.
