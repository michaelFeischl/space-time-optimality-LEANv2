module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramInternal

/-!
# Positivity of the right-Radau weighted monomial Gram form

The weight `1 - t` is strictly positive on the open unit interval. This is
the nondegeneracy input for constructing the orthogonal polynomial whose roots
are the interior right-Radau nodes.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauWeightedGram_pos_internal
    (j : ℕ) (c : Fin (j + 1) → ℝ) (hc : c ≠ 0) :
    0 < ∫ t : ℝ, (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
      ∂(volume.restrict (Ioo 0 1)) := by
  let f : ℝ → ℝ := fun t => ∑ i : Fin (j + 1), t ^ i.val * c i
  let g : ℝ → ℝ := fun t => (1 - t) * (f t) ^ 2
  have hgcont : Continuous g := by
    dsimp [g, f]
    fun_prop
  have hgIntIcc : IntegrableOn g (Icc 0 1) volume :=
    hgcont.continuousOn.integrableOn_compact isCompact_Icc
  have hgInt : Integrable g (volume.restrict (Ioo 0 1)) :=
    hgIntIcc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [g]
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
  have hpos : 0 < ∫ t : ℝ, g t ∂(volume.restrict (Ioo 0 1)) := by
    by_contra hnot
    have hzero : (∫ t : ℝ, g t ∂(volume.restrict (Ioo 0 1))) = 0 :=
      le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hnonneg)
    have hAEzero : ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), f t = 0 := by
      have hAEq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hgInt).mp hzero
      filter_upwards [hAEq, ae_restrict_mem measurableSet_Ioo] with t hgt ht
      have hweight : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hgt).resolve_left hweight)
    have hpzero : heatTemporalPolynomial_ofCoeffs j c =
        (0 : PolynomialModule ℝ ℝ) := by
      apply heatTemporalPolynomial_eq_of_aeEq_Ioo_internal
        (heatTemporalPolynomial_ofCoeffs j c) 0 0 1 (by norm_num)
      filter_upwards [hAEzero] with t ht
      simpa [f, heatTemporalPolynomial_ofCoeffs_eval, smul_eq_mul] using ht
    have hc0 : c = 0 := by
      funext i
      have hi := congrArg (fun p : PolynomialModule ℝ ℝ => p.coeff i.val) hpzero
      simpa [heatTemporalPolynomial_ofCoeffs_coeff, i.isLt] using hi
    exact hc hc0
  simpa only [g, f] using hpos

end SpaceTimeOptimality.Optimality
