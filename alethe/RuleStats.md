# Alethe rule occurrence statistics (`QF_UF_Full` corpus)

Generated 2026-12-20 by scanning every proof file (`.pf`) under
`examples/aletheTests/QFUFTests/QF_UF_Full/` - 8526 files total (4336 cvc5, 4190 veriT), 52GB -
for every literal `:rule <name>` occurrence, via:
```
rg -o -N --no-filename -e ':rule\s+([a-zA-Z0-9_]+)' -r '$1' <files> | sort | uniq -c
```
run separately over the `*cvc5*.pf` and `*verit*.pf` files, then merged by rule name.

**"Supported by SMTCoq" methodology (core rules only):** a rule name is **Yes** if and only if
it is itself a constructor of the `rule` type in `src/trace/smtCertif.ml` (lines 17-226), or is
explicitly named in the comment documenting one of that type's constructors - e.g. `BuildDef`'s
comment lists `and_neg`, `or_pos`, `implies_pos`, `xor_pos1`, `xor_neg1`, `equiv_pos1`,
`equiv_neg1`, `ite_pos1`, `ite_neg1` as the Alethe rules it realizes, so all nine count as
core-supported even though `BuildDef` itself is not an Alethe rule name. **One exception:**
`resolution` is also counted as **Yes**, even though it isn't a `rule` constructor and isn't
named in any `rule` comment - it's realized via the `Res` `clause_kind` constructor, whose
payload type is itself literally named `resolution` in `smtCertif.ml` (the
`and 'hform resolution = { rc1; rc2; rtail }` record a few lines below the `rule` type).
Every other rule name is **No** if it doesn't meet the constructor-or-comment test above - this
includes rules that SMTCoq's OCaml preprocessing (`src/verit/veritAst.ml`) does handle, just not
by treating them as a core/primitive checker rule: some are *elaborated* into a sequence of one
or more core rules before the Coq checker ever sees them (e.g. `cong`, `trans`, `not_not`, the
`*_simplify` family, `aci_simp`, `and_intro`), some compile to the `Res`/`Same` `clause_kind`
constructors (`th_resolution` also via `Res`, like `resolution`, but not granted the same
exception; `contraction`, `symm`, `not_symm` via `Same`), and a few are simply not recognized by
the parser at all (`ac_simp`, `let`, `evaluate`). This is a different, stricter question than
"does SMTCoq's pipeline support this rule without crashing" - see `git log`/earlier revisions of
this file for that framing instead.

Rows are ordered **Yes before No**, and within each group in **decreasing order of total
occurrences**.

## Table

| Rule name | Total | veriT | cvc5 | Core rule in `SmtCertif.rule`? | Notes |
|---|---:|---:|---:|---|---|
| `resolution` | 80,320,081 | 33,375,862 | 46,944,219 | Yes | Exception: realized via the `Res` `clause_kind` constructor, whose payload type is itself literally named `resolution` in `smtCertif.ml` - counted as core despite not being a `rule` constructor and not named in any `rule` comment. |
| `and_pos` | 20,663,609 | 873,088 | 19,790,521 | Yes | Named in `BuildProj`'s comment. |
| `or_neg` | 15,447,591 | 125,208 | 15,322,383 | Yes | Named in `BuildProj`'s comment. |
| `or` | 13,070,412 | 339,397 | 12,731,015 | Yes | Named in `ImmBuildDef`'s comment. |
| `eq_transitive` | 7,921,073 | 7,921,073 | 0 | Yes | Named in `EqTr`'s comment. |
| `equiv_pos2` | 4,680,438 | 357,068 | 4,323,370 | Yes | Named in `BuildDef2`'s comment. |
| `implies_neg1` | 4,470,064 | 4 | 4,470,060 | Yes | Named in `BuildProj`'s comment. |
| `implies_neg2` | 4,470,056 | 0 | 4,470,056 | Yes | Named in `BuildProj`'s comment. |
| `implies` | 4,431,891 | 14 | 4,431,877 | Yes | Named in `ImmBuildDef`'s comment. |
| `and_neg` | 4,408,460 | 53,734 | 4,354,726 | Yes | Named in `BuildDef`'s comment. |
| `equiv1` | 3,354,608 | 20,441 | 3,334,167 | Yes | Named in `ImmBuildDef2`'s comment. |
| `equiv2` | 3,258,540 | 9,351 | 3,249,189 | Yes | Named in `ImmBuildDef`'s comment. |
| `and` | 3,051,988 | 782,504 | 2,269,484 | Yes | Named in `ImmBuildProj`'s comment. |
| `eq_congruent` | 1,114,626 | 1,114,626 | 0 | Yes | Named in `EqCgr`'s comment. |
| `not_and` | 458,828 | 265,270 | 193,558 | Yes | Named in `ImmBuildDef`'s comment. |
| `or_pos` | 314,203 | 153,967 | 160,236 | Yes | Named in `BuildDef`'s comment. |
| `eq_reflexive` | 116,610 | 116,610 | 0 | Yes | Named in `EqTr`'s comment. |
| `eq_congruent_pred` | 53,491 | 53,491 | 0 | Yes | Named in `EqCgrP`'s comment. |
| `ite1` | 4,406 | 2,484 | 1,922 | Yes | Named in `ImmBuildDef`'s comment. |
| `hole` | 4,243 | 0 | 4,243 | Yes | `Hole` is itself a `rule` constructor - admitted as trusted/unverified, but the constructor exists. |
| `ite2` | 2,904 | 1,112 | 1,792 | Yes | Named in `ImmBuildDef2`'s comment. |
| `true` | 2,863 | 0 | 2,863 | Yes | `True` is itself a `rule` constructor, with a matching `(* true : {true} *)` comment. |
| `distinct_elim` | 413 | 172 | 241 | Yes | Named in `DistElim`'s comment. |
| `equiv_pos1` | 369 | 308 | 61 | Yes | Named in `BuildDef`'s comment. |
| `ite_pos1` | 143 | 60 | 83 | Yes | Named in `BuildDef`'s comment. |
| `ite_pos2` | 99 | 38 | 61 | Yes | Named in `BuildDef2`'s comment. |
| `not_or` | 73 | 21 | 52 | Yes | Named in `ImmBuildProj`'s comment. |
| `ite_neg1` | 52 | 24 | 28 | Yes | Named in `BuildDef`'s comment. |
| `false` | 32 | 2 | 30 | Yes | `False` is itself a `rule` constructor, with a matching `(* false : {(not false)} *)` comment. |
| `ite_neg2` | 17 | 6 | 11 | Yes | Named in `BuildDef2`'s comment. |
| `not_equiv1` | 8 | 6 | 2 | Yes | Named in `ImmBuildDef2`'s comment. |
| `not_implies1` | 6 | 0 | 6 | Yes | Named in `ImmBuildProj`'s comment. |
| `not_implies2` | 3 | 0 | 3 | Yes | Named in `ImmBuildProj`'s comment. |
| `not_equiv2` | 2 | 2 | 0 | Yes | Named in `ImmBuildDef`'s comment. |
| `equiv_neg2` | 2 | 0 | 2 | Yes | Named in `BuildDef2`'s comment. |
| `not_ite1` | 1 | 0 | 1 | Yes | Named in `ImmBuildDef`'s comment. |
| `not_ite2` | 1 | 0 | 1 | Yes | Named in `ImmBuildDef2`'s comment. |
| `implies_pos` | 1 | 0 | 1 | Yes | Named in `BuildDef`'s comment. |
| `cong` | 30,403,310 | 9,156,355 | 21,246,955 | **No** | Not named in any `rule` comment; `process_cong` elaborates it into a sequence of core, `BuildDef`/`BuildProj`/`EqCgr`-backed facts resolved together before the checker's final dispatch. |
| `contraction` | 16,585,784 | 4,279,867 | 12,305,917 | **No** | Compiles to the `Same` `clause_kind` constructor (clause-id alias), not a `rule` constructor. |
| `th_resolution` | 16,565,680 | 16,565,680 | 0 | **No** | Also realized via `Res` (same mechanism as `resolution`, with premises folded in reverse before resolving), but not granted the same exception; not itself named in any `rule` comment. |
| `trans` | 12,634,680 | 29,957 | 12,604,723 | **No** | Not named in any `rule` comment; `process_trans` elaborates it into a sequence of core, `EqTr`-backed facts resolved together before the checker's final dispatch. |
| `symm` | 11,451,323 | 0 | 11,451,323 | **No** | Compiles to `Same` (alias), or - for a Boolean/iff-typed flip - an explicit tautology built from core `BuildDef`/`BuildProj`-backed `equiv_pos*`/`equiv_neg*` facts; neither path is itself a `rule` constructor. |
| `refl` | 10,408,562 | 7,092,605 | 3,315,957 | **No** | Distinct from `eq_reflexive` (which *is* named, in `EqTr`'s comment); `refl` itself is not named anywhere in `rule`'s comments. |
| `reordering` | 9,668,214 | 0 | 9,668,214 | **No** | Compiles to `Same` (alias), not a `rule` constructor. |
| `equiv_simplify` | 6,539,109 | 0 | 6,539,109 | **No** | Not named in any `rule` comment; `process_simplify` eliminates it into a sequence of core, `BuildDef`/`BuildProj`-backed `equiv_pos*`/`equiv_neg*` facts resolved together (with a `Hole` fallback for shapes it can't handle). |
| `subproof` | 4,470,052 | 0 | 4,470,052 | **No** | Purely structural (anchor/discharge bookkeeping), not named anywhere in `rule`'s comments; `process_subproof` flattens it into other, core-backed steps. |
| `not_not` | 3,575,593 | 375,830 | 3,199,763 | **No** | Not named in any `rule` comment; `process_notnot` eliminates it before the checker's final dispatch. |
| `rare_rewrite` | 1,692,749 | 0 | 1,692,749 | **No** | Not named in any `rule` comment; compiles to the same internal bucket as `all_simplify`, ultimately admitted via the core `Hole` constructor. |
| `ac_simp` | 921,531 | 921,515 | 16 | **No** | Not recognized by the parser grammar at all (only `aci_simp`, with an "i", is) - every occurrence is a guaranteed `VeritParser.Error`, so the question of core-rule support doesn't even arise. |
| `aci_simp` | 713,839 | 0 | 713,839 | **No** | Not named in any `rule` comment; `generate_acisimp_subproof` elaborates it into sequences of core, `BuildDef`/`BuildProj`-backed `and_neg`/`or_pos`-style facts resolved together (with a `Hole` fallback for shapes - e.g. nested-associativity - it can't handle). |
| `let` | 72,003 | 72,003 | 0 | **No** | Not recognized by the parser grammar at all - no `LetAST` constructor, no `LET`-token `rulename` case. |
| `or_simplify` | 53,893 | 51,341 | 2,552 | **No** | Not named in any `rule` comment; same `process_simplify` elaboration pattern as `equiv_simplify`. |
| `and_simplify` | 51,528 | 45,193 | 6,335 | **No** | Not named in any `rule` comment; same `process_simplify` elaboration pattern. |
| `not_symm` | 43,489 | 0 | 43,489 | **No** | Compiles to `Same`, same as `symm`'s alias path - not a `rule` constructor. |
| `evaluate` | 35,072 | 0 | 35,072 | **No** | Not recognized by the parser grammar at all. |
| `implies_simplify` | 33,239 | 0 | 33,239 | **No** | Not named in any `rule` comment; same `process_simplify` elaboration pattern. |
| `eq_simplify` | 8,789 | 8,789 | 0 | **No** | Not named in any `rule` comment; same `process_simplify` elaboration pattern. |
| `and_intro` | 5,018 | 0 | 5,018 | **No** | Not named in any `rule` comment; `process_and_intro` elaborates it into a core, `BuildDef`-backed `and_neg` fact resolved against its premises. |
| `ite_intro` | 2,799 | 2,799 | 0 | **No** | Not named in any `rule` comment; always admitted via the core `Hole` constructor (trusted, unverified), but `ite_intro` itself isn't that constructor. |
| `not_simplify` | 570 | 570 | 0 | **No** | Not named in any `rule` comment; same `process_simplify` elaboration pattern. |
| `bfun_elim` | 64 | 64 | 0 | **No** | Not named in any `rule` comment; always admitted via the core `Hole` constructor (trusted, unverified), but `bfun_elim` itself isn't that constructor. |

## Summary

- **62 distinct rule names** occur across the corpus; **38 are core rules** of `SmtCertif.rule`
  (either a constructor itself - `True`, `False`, `Hole` - named in another constructor's
  comment - mostly the `BuildDef`/`BuildDef2`/`BuildProj`/`ImmBuildDef`/`ImmBuildDef2`/
  `ImmBuildProj`/`EqTr`/`EqCgr`/`EqCgrP`/`DistElim` family - or, for `resolution` alone, the one
  explicit exception described above). **24 are not core rules.**
- Occurrence-weighted, the 38 core rules account for 171,622,207 of the 297,559,097 total
  `:rule` occurrences scanned (about 58%); the remaining 42% are rules SMTCoq handles (when it
  does) by elaborating them into sequences of core rules in OCaml, by routing them through the
  `Res`/`Same` `clause_kind` constructors without the `resolution` exception (`th_resolution`,
  `contraction`, `symm`, `not_symm`), or - for `ac_simp`, `let`, `evaluate` - not at all.
- `th_resolution` (16,565,680 occurrences) uses the exact same underlying `Res` mechanism as
  `resolution` but is **not** granted the same exception, since `th_resolution` itself is never
  named anywhere in `smtCertif.ml` the way the `resolution` record type is.
- Three rules are not even parseable: `ac_simp` (921,531), `let` (72,003), `evaluate` (35,072) -
  these are "No" for the stronger reason that the parser rejects them outright, not merely
  because they're non-core.
