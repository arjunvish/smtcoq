# `aci_simp` / `ac_simp` rule analysis

This file is maintained separately from `Results.md` because `run_experiment.py` fully
regenerates `Results.md` on every run (it has no concept of hand-added sections, and will
silently erase anything appended to it) - this analysis is manual and should be preserved across
reruns instead.

## `aci_simp` rule analysis

Every cvc5 `.pf` file containing at least one `:rule aci_simp` step (3949 files, 17GB) was scanned:
for each step, the clause's sole literal was resolved through the file's own `:named` bindings
(following `(! TERM :named NAME)` wrappers and bare-name references alike) down to its underlying
term, to confirm the clause shape and classify both sides' top-level operator.

- Files scanned: 3949
- Total `aci_simp` steps: 713678
- Steps not matching a singleton `(= X Y)` clause: 0 - confirmed every occurrence is exactly `x = y`

Per-side operator counts (each step contributes one count per side, so the total across this table
is 2 x 713678):

| Operator | Count |
|---|---|
| or | 723959 |
| and | 618917 |
| not | 57875 |
| = | 26363 |
| ATOM (bare constant/variable) | 134 |
| p1 / p3 / p5 (bitvector predicates) | 36 / 36 / 30 |
| GrEq_1_32_32 | 2 |
| Extract_1_0_0_2 / Extract_1_1_1_2 | 2 / 2 |

Same-operator steps (pure AC-normalization, both sides the same operator):

| Operator | Count |
|---|---|
| or | 332397 |
| and | 296788 |

Different-operator combinations (a collapse, not a pure normalization - almost always a singleton
`and`/`or`/`not` reducing to its sole argument's own shape):

| Combination | Count |
|---|---|
| (not, or) | 56410 |
| (=, and) | 23725 |
| (=, or) | 2638 |
| (and, not) | 1465 |
| (ATOM, and) | 132 |
| (or, p1) | 36 |
| (or, p3) | 36 |
| (or, p5) | 30 |
| (and, or) | 13 |
| (ATOM, or) | 2 |
| (GrEq_1_32_32, and) | 2 |
| (Extract_1_0_0_2, and) | 2 |
| (Extract_1_1_1_2, and) | 2 |

### Example step per category

For each category, the smallest real occurrence in the corpus was picked, then fully expanded:
every `@p_N` reference (the proof's own term-sharing mechanism) was substituted, recursively, by
its definition, so the step shown below is self-contained and contains no sharing - unlike the
real certificate's own `(cl @p_N)`/`(cl (= @p_N @p_M))` form (shown too, for traceability), every
occurrence of `aci_simp` in the corpus does use at least one `@p_N` reference on one or both
sides.

**Same-operator (pure AC-normalization):**

| Category | Source file | Raw step (as written in the proof) | Expanded (sharing-free) |
|---|---|---|---|
| (and, and) | `2018-Goel-hwbench/QF_UF_peg_solitaire.6.prop1_ab_br_max_cvc5.pf` | `(step t4429 (cl @p_12379) :rule aci_simp)` | `(= (and (= y$n0s8 (BitWiseXor_8_8_8 y$n1s8 y$v_a_5)) (= y$n1s8 (BitWiseXor_8_8_8 y$n1s8 y$v_a_5)) (= y$n1s8 (BitWiseXor_8_8_8 y$n1s8 y$v_a_5))) (and (= y$n0s8 (BitWiseXor_8_8_8 y$n1s8 y$v_a_5)) (= y$n1s8 (BitWiseXor_8_8_8 y$n1s8 y$v_a_5))))` |
| (or, or) | `20170829-Rodin/smt4057580428149921510_cvc5.pf` | `(step t32 (cl (= @p_20 @p_17)) :rule aci_simp)` | `(= (or (and prt grn_MR) false (and (not prt) rd1) false (and grn_MR (not prt)) (and rd1 prt)) (or (and prt grn_MR) (and (not prt) rd1) (and grn_MR (not prt)) (and rd1 prt)))` |

**Different-operator (a collapse, not a pure normalization):**

| Category | Source file | Raw step (as written in the proof) | Expanded (sharing-free) |
|---|---|---|---|
| (not, or) | `NEQ/NEQ006_size6_cvc5.pf` | `(step t3 (cl @p_3675) :rule aci_simp)` | `(= (or (not (p4 c_4 c_4)) (not (p4 c_4 c_4))) (not (p4 c_4 c_4)))` |
| (=, and) | `QG-classification/qg5/gensys_icl1066_cvc5.pf` | `(step t951 (cl @p_3265) :rule aci_simp)` | `(= (and (= (op e4 e4) e4) (= (op e4 e4) e4)) (= (op e4 e4) e4))` |
| (=, or) | `QG-classification/loops6/gensys_icl087_cvc5.pf` | `(step t7 (cl (= @p_1620 @p_2)) :rule aci_simp)` | `(= (or (= (op e5 e5) e5) (= (op e5 e5) e5)) (= (op e5 e5) e5))` |
| (and, not) | `QG-classification/loops6/iso_icl107_cvc5.pf` | `(step t6 (cl (= @p_948 @p_532)) :rule aci_simp)` | `(= (and (not (= (op e5 e5) e5)) (not (= (op e5 e5) e5))) (not (= (op e5 e5) e5)))` |
| (ATOM, and) | `2018-Goel-hwbench/QF_UF_schedule_world.2.prop1_ab_br_max_cvc5.pf` | `(step t1529 (cl (= @p_893 y$973)) :rule aci_simp)` | `(= (and true y$973) y$973)` |
| (or, p1) | `NEQ/NEQ006_size3_cvc5.pf` | `(step t722 (cl (= @p_804 @p_437)) :rule aci_simp)` | `(= (or false (p1 c_2 c_2)) (p1 c_2 c_2))` |
| (or, p3) | `NEQ/NEQ006_size3_cvc5.pf` | `(step t3402 (cl (= @p_863 @p_343)) :rule aci_simp)` | `(= (or (p3 c_1 c_1) false) (p3 c_1 c_1))` |
| (or, p5) | `NEQ/NEQ041_size6_cvc5.pf` | `(step t49 (cl (= @p_652 @p_274)) :rule aci_simp)` | `(= (or false (p5 c_4 (f1 c_4))) (p5 c_4 (f1 c_4)))` |
| (and, or) | `2018-Goel-hwbench/QF_UF_itc99_b13_ab_cti_max_cvc5.pf` | `(step t2023 (cl (= @p_756 @p_755)) :rule aci_simp)` | `(= (and true true (or (not true) (not y$689))) (or (not true) (not y$689)))` |
| (ATOM, or) | `2018-Goel-hwbench/QF_UF_itc99_b13_ab_cti_max_cvc5.pf` | `(step t1346 (cl (= @p_1054 y$shot)) :rule aci_simp)` | `(= (or false y$shot) y$shot)` |
| (GrEq_1_32_32, and) | `2018-Goel-hwbench/QF_UF_pgm_protocol.4.prop5_ab_reg_max_cvc5.pf` | `(step t7526 (cl (= @p_869 @p_868)) :rule aci_simp)` | `(= (and (GrEq_1_32_32 (Concat_32_8_24 (ite y$6640 (ite true y$v_x (Extract_8_7_0_32 (Add_32_32_32 y$n1s32 (Concat_32_8_24 y$v_x y$n0s24)))) (Extract_8_7_0_32 (Add_32_32_32 y$n1s32 (Concat_32_8_24 y$v_x y$n0s24)))) y$n0s24) y$n9s32) true) (GrEq_1_32_32 (Concat_32_8_24 (ite y$6640 (ite true y$v_x (Extract_8_7_0_32 (Add_32_32_32 y$n1s32 (Concat_32_8_24 y$v_x y$n0s24)))) (Extract_8_7_0_32 (Add_32_32_32 y$n1s32 (Concat_32_8_24 y$v_x y$n0s24)))) y$n0s24) y$n9s32))` |
| (Extract_1_0_0_2, and) | `2018-Goel-hwbench/QF_UF_itc99_b12_ab_br_max_cvc5.pf` | `(step t4281 (cl (= @p_2271 @p_2270)) :rule aci_simp)` | `(= (and (Extract_1_0_0_2 (ite y$104 y$n0s2 y$n3s2)) true true true true true) (Extract_1_0_0_2 (ite y$104 y$n0s2 y$n3s2)))` |
| (Extract_1_1_1_2, and) | `2018-Goel-hwbench/QF_UF_itc99_b12_ab_br_max_cvc5.pf` | `(step t4283 (cl (= @p_2267 @p_2266)) :rule aci_simp)` | `(= (and (Extract_1_1_1_2 (ite y$104 y$n0s2 y$n3s2)) true true true true true) (Extract_1_1_1_2 (ite y$104 y$n0s2 y$n3s2)))` |

## `ac_simp` rule analysis

A distinct rule from `aci_simp` (confirmed via an exact-token check - `ac_simp` never appears as a
substring match inside `aci_simp`, and there is no third rule like `ac_simplify` to confuse the
two with). Every `.pf` file containing at least one `:rule ac_simp` step (3922 files) was scanned
with the same method as `aci_simp`: for each step, the clause's sole literal was resolved through
the file's own `:named` bindings down to its underlying term, to confirm the clause shape and
classify both sides' top-level operator.

Unlike the `aci_simp` scan, this corpus's size tail was hit directly this time: three attempts to
read every file - including a handful of multi-hundred-MB to 4.3GB outlier `.pf` files (the same
sheer-size-outlier class as `cong/02`/`trans/01`/`eq_diamond19` elsewhere in this document) - OOM-
killed the analysis script itself (confirmed via `dmesg`: `Out of memory: Killed process ... python3`,
twice, each a different run). Fixed by adding the same kind of per-file size cap this project
already uses elsewhere for this exact failure class, rather than by debugging the analysis script
further: files over 20MB are skipped.

- Files matching `:rule ac_simp`: 3922
- Files skipped for size (> 20MB): 98 (listed in full in the raw script output; largest skipped:
  a 4.3GB `NEQ015_size6_verit.pf`)
- Files actually scanned: 3824
- Total `ac_simp` steps: 868434
- Steps not matching a singleton `(= X Y)` clause: 0 - confirmed every occurrence is exactly `x = y`,
  same as `aci_simp`

Per-side operator counts (each step contributes one count per side, so the total across this table
is 2 x 868434):

| Operator | Count |
|---|---|
| or | 868549 |
| and | 789560 |
| not | 49723 |
| = | 29036 |

Same-operator steps (pure AC-normalization, both sides the same operator):

| Operator | Count |
|---|---|
| or | 409413 |
| and | 380262 |

Different-operator combinations (a collapse, not a pure normalization):

| Combination | Count |
|---|---|
| (not, or) | 49723 |
| (=, and) | 29036 |

Notably simpler than `aci_simp`'s own breakdown: no bare-constant/variable (`ATOM`) side, no
bitvector-predicate or `Extract`/`GrEq` collapses turned up anywhere in the scanned `ac_simp`
occurrences - every step seen reduces to exactly one of these four shapes.

### Example step per category

Same methodology as `aci_simp`: smallest real occurrence per category, fully expanded (every
`@p_N` sharing reference substituted recursively by its definition).

**Same-operator (pure AC-normalization):**

| Category | Source file | Raw step (as written in the proof) | Expanded (sharing-free) |
|---|---|---|---|
| (and, and) | `2018-Goel-hwbench/QF_UF_h_Arbiter_ab_reg_max_cvc5.pf` | `(step t1155 (cl (= @p_666 @p_667)) :rule ac_simp)` | `(= (and (= y$controllerB.state y$n2s2) false false) (and (= y$controllerB.state y$n2s2) false))` |
| (or, or) | `SEQ/SEQ020_size2_verit.pf` | `(step t171 (cl (= @p_793 @p_1153)) :rule ac_simp)` | `(= (or (= c_0 c_0) (not (p3 c_0)) (= c_0 c_0) (p14 c_0 c_0 c_0) (not (p3 c_0)) (not (p3 c_0)) (= c_0 c_0) (p10 c_0 (f13 c_0 c_0 c_0))) (or (= c_0 c_0) (not (p3 c_0)) (p14 c_0 c_0 c_0) (p10 c_0 (f13 c_0 c_0 c_0))))` |

**Different-operator (a collapse, not a pure normalization):**

| Category | Source file | Raw step (as written in the proof) | Expanded (sharing-free) |
|---|---|---|---|
| (not, or) | `NEQ/NEQ004_size4_verit.pf` | `(step t9 (cl (= @p_416 @p_38)) :rule ac_simp)` | `(= (or (not (p4 c_0 c_0)) (not (p4 c_0 c_0))) (not (p4 c_0 c_0)))` |
| (=, and) | `QG-classification/qg5/iso_icl1147_verit.pf` | `(step t144 (cl (= @p_1313 @p_96)) :rule ac_simp)` | `(= (and (= e0 (op e0 e0)) (= e0 (op e0 e0))) (= e0 (op e0 e0)))` |
