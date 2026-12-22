# Lean 4 Formalization: The Word Problem for the S Combinator Is Decidable

Standalone Lean 4 formalization accompanying *The word problem for the S combinator is decidable* ([RTA Problem 97](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/97.html)).

The entire decision procedure and correctness proof (Sections 1–6 and Appendices A–F) are formalized end to end using only Lean 4 and its standard library, with no external dependencies. The problem statement itself is isolated in [`SC/Problem97.lean`](SC/Problem97.lean) using only binary trees over `S`, context-closed single-step reduction, and finite undirected paths.

## Requirements

- [elan](https://github.com/leanprover/elan) (automatically selects Lean `v4.37.0-rc1` from `lean-toolchain`)

## Build and Verify

```bash
lake build                       # build all modules
lake env lean CheckAxioms.lean   # verify axiom dependencies of exported theorems
```

## Paper Correspondence

All main declarations are re-exported in [`SWordProblem.lean`](SWordProblem.lean).

| Paper Result | Declaration in `SWordProblem` | Module |
| --- | --- | --- |
| Theorem 1.1 (Decidability of RTA Problem 97) | `theorem_1_1_rta97_correct`, `theorem_1_1_decide_conversion` | `SC/Answer97.lean` |
| Theorem 1.1 (Termination & equivalence on `Term`) | `theorem_1_1_terminates`, `theorem_1_1_word_problem`, `theorem_1_1_equivalent_iff` | `SC/WP/Decision.lean` |
| Proposition 2.1 (Head & Böhm-tree decidability) | `proposition_2_1_head_decidable`, `proposition_2_1_bohm_decidable` | `SC/HeadDecision.lean`, `SC/BT/Compare.lean` |
| Proposition 2.1 (Ray classification, clock & root jumps) | `proposition_2_1_ray_settles`, `proposition_2_1_clock_step`, `proposition_2_1_clock_same`, `proposition_2_1_jump_wf` | `SC/Classification.lean`, `SC/Clock.lean`, `SC/Top.lean` |
| Lemma 2.2 (Termination of a row) | `lemma_2_2_row_terminates` | `SC/Row/Termination.lean` |
| Lemma 2.3 (Bottom & top alignment) | `lemma_2_3_bottom_align`, `lemma_2_3_top_align` | `SC/Level/Align.lean` |
| Proposition 2.4 (Admissibility & factorization of `F(R)`) | `proposition_2_4_next_down`, `proposition_2_4_next_factor` | `SC/Level/Refine.lean` |
| Lemma 2.5 (Row characterization & decidability of `R_n`) | `lemma_2_5_row_iff`, `lemma_2_5_decide_level` | `SC/Level/Decide.lean` |
| Lemma 3.1 (Cut partial order & common refinement) | `lemma_3_1_antisymm`, `lemma_3_1_strict`, `lemma_3_1_common_refinement` | `SC/WP/Quotient.lean`, `SC/WP/Align.lean` |
| Lemma 3.2 (Transfer & first coefficient clash) | `lemma_3_2_transfer`, `lemma_3_2_clash` | `SC/WP/Align.lean` |
| Lemma 3.3 (Equality on cones `C(W)`) | `lemma_3_3_cone` | `SC/WP/Cone.lean` |
| Proposition 3.4 (Heavy bounds & finiteness of `u(T)`, `A(Y)`) | `proposition_3_4_heavy_unary`, `proposition_3_4_heavy_ordered`, `proposition_3_4_unaries_finite`, `proposition_3_4_crossing_finite` | `SC/WP/Heavy.lean`, `SC/WP/Unaries.lean`, `SC/WP/Spans.lean` |
| Lemma 3.5 (Enlargement `Λ` & cold exclusion) | `lemma_3_5_lambda_trans`, `lemma_3_5_lambda_common`, `lemma_3_5_lambda_cold` | `SC/WP/Lambda.lean` |
| Proposition 4.1 (Transfinite filtration & well-founded measure) | `proposition_4_1_filtration_coverage`, `proposition_4_1_stage_falls` | `SC/WP/Coverage.lean`, `SC/WP/Rank.lean` |
| Lemma 4.2 (History intervals & ordered endings) | `lemma_4_2_zone_ordered`, `lemma_4_2_last_ordered` | `SC/WP/History.lean` |
| Lemma 4.3 (Unordered last step tail sequence) | `lemma_4_3_unordered_tail` | `SC/WP/Backtrack.lean` |
| Lemma 4.4 (Synchronization of histories) | `lemma_4_4_synchronization` | `SC/WP/Backtrack.lean` |
| Corollary 4.5 (Same-base synchronized descent) | `corollary_4_5_repeat_descent` | `SC/WP/Descent.lean` |
| Theorem 5.1 (Intersection `E` equals conversion) | `theorem_5_1_intersection`, `theorem_5_1_quotient_eq` | `SC/WP/Decision.lean`, `SC/WP/Coverage.lean` |
| Proposition 6.1 (Positive witness & finite accepting depth) | `proposition_6_1_layers_iff` | `SC/Row/Layers.lean` |
| Lemma B.1 (Finite presentations) | `lemma_B_1_representable` | `SC/ForestTower.lean` |
| Lemma C.1 (Finite edge subdivision) | `lemma_C_1_finite_subdivision` | `SC/Row/Finite.lean` |
| Lemma F.1 (Unique least common reduct & factorization) | `lemma_F_1_least_reduct`, `lemma_F_1_least_factor` | `SC/Least.lean` |
