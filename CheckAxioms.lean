import SWordProblem

/-!
Verify axiom dependencies of all exported theorems in `SWordProblem`.
Every declaration below should depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Section 1: The word problem
#print axioms SWordProblem.theorem_1_1_rta97_correct
#print axioms SWordProblem.theorem_1_1_decide_conversion
#print axioms SWordProblem.theorem_1_1_terminates
#print axioms SWordProblem.theorem_1_1_word_problem
#print axioms SWordProblem.theorem_1_1_equivalent_iff

-- Section 2: Comparison of right spines
#print axioms SWordProblem.proposition_2_1_head_decidable
#print axioms SWordProblem.proposition_2_1_bohm_decidable
#print axioms SWordProblem.proposition_2_1_ray_settles
#print axioms SWordProblem.proposition_2_1_clock_step
#print axioms SWordProblem.proposition_2_1_clock_same
#print axioms SWordProblem.proposition_2_1_jump_wf
#print axioms SWordProblem.lemma_2_2_row_terminates
#print axioms SWordProblem.lemma_2_3_bottom_align
#print axioms SWordProblem.lemma_2_3_top_align
#print axioms SWordProblem.proposition_2_4_next_down
#print axioms SWordProblem.proposition_2_4_next_factor
#print axioms SWordProblem.lemma_2_5_row_iff
#print axioms SWordProblem.lemma_2_5_decide_level

-- Section 3: Cuts in a right spine
#print axioms SWordProblem.lemma_3_1_antisymm
#print axioms SWordProblem.lemma_3_1_strict
#print axioms SWordProblem.lemma_3_1_common_refinement
#print axioms SWordProblem.lemma_3_2_transfer
#print axioms SWordProblem.lemma_3_2_clash
#print axioms SWordProblem.lemma_3_3_cone
#print axioms SWordProblem.proposition_3_4_heavy_unary
#print axioms SWordProblem.proposition_3_4_heavy_ordered
#print axioms SWordProblem.proposition_3_4_unaries_finite
#print axioms SWordProblem.proposition_3_4_crossing_finite
#print axioms SWordProblem.lemma_3_5_lambda_trans
#print axioms SWordProblem.lemma_3_5_lambda_common
#print axioms SWordProblem.lemma_3_5_lambda_cold

-- Section 4: Origins of coefficients and synchronized histories
#print axioms SWordProblem.proposition_4_1_filtration_coverage
#print axioms SWordProblem.proposition_4_1_stage_falls
#print axioms SWordProblem.lemma_4_2_zone_ordered
#print axioms SWordProblem.lemma_4_2_last_ordered
#print axioms SWordProblem.lemma_4_3_unordered_tail
#print axioms SWordProblem.lemma_4_4_synchronization
#print axioms SWordProblem.corollary_4_5_repeat_descent

-- Section 5: Correctness for unequal inputs
#print axioms SWordProblem.theorem_5_1_intersection
#print axioms SWordProblem.theorem_5_1_quotient_eq

-- Section 6 & Appendices
#print axioms SWordProblem.proposition_6_1_layers_iff
#print axioms SWordProblem.lemma_B_1_representable
#print axioms SWordProblem.lemma_C_1_finite_subdivision
#print axioms SWordProblem.lemma_F_1_least_reduct
#print axioms SWordProblem.lemma_F_1_least_factor
