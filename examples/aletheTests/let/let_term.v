(* Demonstrates the open "Unparseable Alethe token: 'let'" gap (the dominant veriT error
   category in examples/aletheTests/QFUFTests/Results.md, ~3900 files): veriT's proof format
   allows an SMT-LIB `(let ((x a)) ...)` binder directly inside a term (e.g. the formula an
   `assume` step introduces), but veritParser.mly's `term` grammar has no production for it at
   all - real occurrences are typically buried deep inside a large, `:named`-shared assumed
   formula (see QF_UF_Representative/let/01 for a real, ~3300-line corpus instance), which this
   file reduces to the smallest possible case: a single `let`-bound term in an `assume`. Fails
   immediately at parse time with `VeritParser.Error`, before any clause-level checking even
   starts - confirmed to reproduce the exact same error shape as the real corpus files
   (cursor landing one character past the end of the `let` token, per the lexer-reads-ahead
   behavior documented in CLAUDE.md's `extract_pf_token` notes). This is a known, open,
   unfixed gap (not a verified before/after fix) - see CLAUDE.md session 4/5/6's notes on `let`
   needing real local-scope-binding semantics (reusing the existing `STerm`/`NTerm` sharing
   machinery, to avoid exponential blowup from eager substitution) rather than a mechanical
   grammar patch. *)

Add Rec LoadPath "../../../src" as SMTCoq.
Require Import SMTCoq.SMTCoq.
Require Import Bool.

Section LetTerm.
  Verit_Checker "let_term.smt2" "let_term.pf".
End LetTerm.
