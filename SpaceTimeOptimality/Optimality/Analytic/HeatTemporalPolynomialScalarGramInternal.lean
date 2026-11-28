module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positive scalar Gram form of temporal monomials on a positive slab

The scalar form is the integral of the square of a finite monomial sum.
Uniform lower bounds and tensorization to spatial L² coefficients are
separate steps.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A nonzero scalar coefficient vector has strictly positive monomial
Gram energy on every positive open time slab. -/
theorem heatTemporalScalarGram_pos_of_ne_zero_internal
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (c : Fin (j + 1) → ℝ) (hc : c ≠ 0) :
    0 < ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
      ∂(volume.restrict (Ioo a b)) := by
  let f : ℝ → ℝ := fun t => ∑ i : Fin (j + 1), t ^ i.val * c i
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hqcont : Continuous (fun t => (f t) ^ 2) := hfcont.pow 2
  have hIntIcc : IntegrableOn (fun t => (f t) ^ 2) (Icc a b) volume :=
    hqcont.continuousOn.integrableOn_compact isCompact_Icc
  have hInt : Integrable (fun t => (f t) ^ 2)
      (volume.restrict (Ioo a b)) :=
    hIntIcc.mono_set Ioo_subset_Icc_self
  have hnonneg : ∀ t : ℝ, 0 ≤ (f t) ^ 2 := fun t => sq_nonneg _
  have hpos : 0 < ∫ t : ℝ, (f t) ^ 2
      ∂(volume.restrict (Ioo a b)) := by
    by_contra hnot
    have hzero : (∫ t : ℝ, (f t) ^ 2
        ∂(volume.restrict (Ioo a b))) = 0 :=
      le_antisymm (le_of_not_gt hnot) (integral_nonneg hnonneg)
    have hAEzero : ∀ᵐ t ∂(volume.restrict (Ioo a b)), f t = 0 := by
      have hAEq := (integral_eq_zero_iff_of_nonneg hnonneg hInt).mp hzero
      filter_upwards [hAEq] with t ht
      exact eq_zero_of_pow_eq_zero ht
    have hpzero : heatTemporalPolynomial_ofCoeffs j c =
        (0 : PolynomialModule ℝ ℝ) := by
      apply heatTemporalPolynomial_eq_of_aeEq_Ioo_internal
        (heatTemporalPolynomial_ofCoeffs j c) 0 a b hab
      filter_upwards [hAEzero] with t ht
      simpa [f, heatTemporalPolynomial_ofCoeffs_eval, smul_eq_mul] using ht
    have hc0 : c = 0 := by
      funext i
      have hi := congrArg (fun p : PolynomialModule ℝ ℝ => p.coeff i.val) hpzero
      simpa [heatTemporalPolynomial_ofCoeffs_coeff, i.isLt] using hi
    exact hc hc0
  simpa only [f] using hpos

end SpaceTimeOptimality.Optimality
