import SC.Answer97

/-!
Top-level entry point re-exporting all main results of
*The word problem for the S combinator is decidable* (RTA Problem 97).
-/

namespace SWordProblem

open Starling Starling.WP

/-! ## Section 1: The word problem -/

/-- Theorem 1.1: `RTA97.answer` decides finite-path conversion on `RTA97.Expr`. -/
abbrev theorem_1_1_rta97_correct := @RTA97.correct

/-- Theorem 1.1: Constructive decidability of `RTA97.Converts`. -/
abbrev theorem_1_1_decide_conversion := @RTA97.decideConversion

/-- Theorem 1.1: Termination of the iterative layer search at some finite depth. -/
abbrev theorem_1_1_terminates := @Starling.Level.terminates

/-- Theorem 1.1: Decidability of conversion on `Starling.Term`. -/
abbrev theorem_1_1_word_problem := @Starling.wordProblem

/-- Theorem 1.1: Correctness of the Boolean procedure `Starling.equivalent`. -/
abbrev theorem_1_1_equivalent_iff := @Starling.equivalent_iff

/-! ## Section 2: Comparison of right spines -/

/-- Proposition 2.1: Existence of a head normal form is decidable. -/
abbrev proposition_2_1_head_decidable := @Starling.decideHead

/-- Proposition 2.1: Böhm-tree equality is decidable. -/
abbrev proposition_2_1_bohm_decidable := @Starling.BT.decideSame

/-- Proposition 2.1: Every ray either stops or enters the literal family `Z_{m,n}`. -/
abbrev proposition_2_1_ray_settles := @Starling.settles

/-- Proposition 2.1: A ray step advances the clock by one. -/
abbrev proposition_2_1_clock_step := @Starling.Ray.clock_step

/-- Proposition 2.1: The ray clock is invariant under Böhm-tree equality. -/
abbrev proposition_2_1_clock_same := @Starling.Ray.clock_same

/-- Proposition 2.1: Successive root jumps are well-founded (finite). -/
abbrev proposition_2_1_jump_wf := @Starling.jump_wf

/-- Lemma 2.2: The row-comparison loop terminates on all finite edge lists. -/
abbrev lemma_2_2_row_terminates := @Starling.Row.run_wf

/-- Lemma 2.3: Bottom alignment for matching refinements. -/
abbrev lemma_2_3_bottom_align := @Starling.Level.Match.take

/-- Lemma 2.3: Top alignment for matching refinements. -/
abbrev lemma_2_3_top_align := @Starling.Level.Match.top

/-- Proposition 2.4: `F(R)` is contained in `R`. -/
abbrev proposition_2_4_next_down := @Starling.Level.Next.down

/-- Proposition 2.4: Factorization of `F(R)` across applications. -/
abbrev proposition_2_4_next_factor := @Starling.Level.Next.factor

/-- Lemma 2.5: Characterization of `F(R)` via `Row.compare`. -/
abbrev lemma_2_5_row_iff := @Starling.Level.next_iff

/-- Lemma 2.5: Decidability of every finite level `R_n`. -/
abbrev lemma_2_5_decide_level := @Starling.Level.decideLevel

/-! ## Section 3: Cuts in a right spine -/

/-- Lemma 3.1: Antisymmetry of the cut order `≤`. -/
abbrev lemma_3_1_antisymm := @Starling.WP.Lo.antisymm

/-- Lemma 3.1: Strictness `z < f z` of left multiplication. -/
abbrev lemma_3_1_strict := @Starling.WP.under

/-- Lemma 3.1: Common refinement of two paths across the same interval. -/
abbrev lemma_3_1_common_refinement := @Starling.WP.Path.merge

/-- Lemma 3.2 (Transfer): Order-preserving transfer of cuts across `E`. -/
abbrev lemma_3_2_transfer := @Starling.WP.E.transfer

/-- Lemma 3.2 (Transfer): First unequal pair of coefficients over a common base. -/
abbrev lemma_3_2_clash := @Starling.WP.Path.bad

/-- Lemma 3.3: `E` coincides with equality on every cone `C(W)`. -/
abbrev lemma_3_3_cone := @Starling.WP.E.cone

/-- Proposition 3.4: Unary-head bound over a heavy base. -/
abbrev proposition_3_4_heavy_unary := @Starling.WP.Heavy.unary

/-- Proposition 3.4: Ordered binary-head bound above a heavy base. -/
abbrev proposition_3_4_heavy_ordered := @Starling.WP.Heavy.ordered

/-- Proposition 3.4: Finiteness of unary cuts below any term. -/
abbrev proposition_3_4_unaries_finite := @Starling.WP.unaries

/-- Proposition 3.4: Finiteness of bases reaching or crossing a cut `Y`. -/
abbrev proposition_3_4_crossing_finite := @Starling.WP.crossing

/-- Lemma 3.5: Transitivity of the enlargement `Λ`. -/
abbrev lemma_3_5_lambda_trans := @Starling.WP.Lambda.trans

/-- Lemma 3.5: Terms in `Λ(W) \ ↓W` share no heavy cut with `W`. -/
abbrev lemma_3_5_lambda_common := @Starling.WP.Lambda.common

/-- Lemma 3.5: Cold-term exclusion across `Λ`. -/
abbrev lemma_3_5_lambda_cold := @Starling.WP.Lambda.matchCold

/-! ## Section 4: Origins of coefficients and synchronized histories -/

/-- Proposition 4.1: Coverage of the transfinite filtration up to `ω + ω`. -/
abbrev proposition_4_1_filtration_coverage := @Starling.WP.full

/-- Proposition 4.1: Well-foundedness of the lexicographic measure `λ` on stages. -/
abbrev proposition_4_1_stage_falls := @Starling.WP.Stage.falls

/-- Lemma 4.2: Binary heads strictly above `X` inside `M_X(f)` are ordered. -/
abbrev lemma_4_2_zone_ordered := @Starling.WP.Zone.ordered

/-- Lemma 4.2: Ordered final step places the coefficient in `C(W)` and `M_X(f)`. -/
abbrev lemma_4_2_last_ordered := @Starling.WP.Last.ordered

/-- Lemma 4.3: Constrained tail sequence for an unordered last step. -/
abbrev lemma_4_3_unordered_tail := @Starling.WP.Last.back

/-- Lemma 4.4 (Synchronization): Forced intermediate bases and second children. -/
abbrev lemma_4_4_synchronization := @Starling.WP.Orbit.agree

/-- Corollary 4.5: Same-base tail descent for synchronized histories. -/
abbrev corollary_4_5_repeat_descent := @Starling.WP.Repeat.descend

/-! ## Section 5: Correctness for unequal inputs -/

/-- Theorem 5.1: Intersection of all finite levels coincides with conversion. -/
abbrev theorem_5_1_intersection := @Starling.Level.limit_iff_join

/-- Theorem 5.1 (quotient form): `E` is equality in `T / ≡`. -/
abbrev theorem_5_1_quotient_eq := @Starling.WP.E.eq

/-! ## Section 6 & Appendices: Least common reduct and auxiliary milestones -/

/-- Proposition 6.1: Convertible pairs accept at some finite layer depth. -/
abbrev proposition_6_1_layers_iff := @Starling.Row.layers_iff

/-- Lemma B.1: Every finite term reduces to a finite presentation. -/
abbrev lemma_B_1_representable := @Starling.BT.forest

/-- Lemma C.1: Finite subdivision of every spine edge into stable, pair, and return leaves. -/
abbrev lemma_C_1_finite_subdivision := @Starling.Row.finite

/-- Lemma F.1: Existence and uniqueness of the least common reduct. -/
abbrev lemma_F_1_least_reduct := @Starling.Join.unique_least

/-- Lemma F.1: Factorization of the least common reduct across application. -/
abbrev lemma_F_1_least_factor := @Starling.Least.app

end SWordProblem
