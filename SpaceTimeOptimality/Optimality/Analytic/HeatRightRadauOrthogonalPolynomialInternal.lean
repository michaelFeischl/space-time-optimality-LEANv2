module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalPolynomial
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeffCharacterization

/-!
# The monic weighted orthogonal polynomial for right-Radau nodes

This file constructs the polynomial, not its roots or quadrature rule.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrthogonalCoeff_orthogonal_internal
    (j : ℕ) (m : Fin (j + 1)) :
    (∫ t : ℝ, (1 - t) *
      (t ^ (j + 1) -
        ∑ i : Fin (j + 1), t ^ i.val * heatRightRadauOrthogonalCoeff_internal j i) *
        t ^ m.val ∂(volume.restrict (Ioo 0 1))) = 0 := by
  have h := (heatRightRadauOrthogonalCoeff_iff j
    (heatRightRadauOrthogonalCoeff_internal j)).2 rfl
  have hmon := h (X ^ m.val) (by simp; omega)
  simpa only [eval_pow, eval_X] using hmon

theorem heatRightRadauOrthogonalPolynomial_eval_internal (j : ℕ) (t : ℝ) :
    (heatRightRadauOrthogonalPolynomial_internal j).eval t =
      t ^ (j + 1) -
        ∑ i : Fin (j + 1), t ^ i.val * heatRightRadauOrthogonalCoeff_internal j i := by
  unfold heatRightRadauOrthogonalPolynomial_internal
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem heatRightRadauOrthogonalPolynomial_monic_internal (j : ℕ) :
    (heatRightRadauOrthogonalPolynomial_internal j).Monic := by
  unfold heatRightRadauOrthogonalPolynomial_internal
  apply monic_X_pow_sub
  exact degree_sum_fin_lt _

theorem heatRightRadauOrthogonalPolynomial_degree_internal (j : ℕ) :
    (heatRightRadauOrthogonalPolynomial_internal j).natDegree = j + 1 := by
  have hdeg := degree_sum_fin_lt
    (fun i : Fin (j + 1) => heatRightRadauOrthogonalCoeff_internal j i)
  apply natDegree_eq_of_degree_eq_some
  unfold heatRightRadauOrthogonalPolynomial_internal
  rw [degree_sub_eq_left_of_degree_lt (by simpa using hdeg), degree_X_pow]

theorem heatRightRadauOrthogonalPolynomial_orthogonal_internal
    (j : ℕ) (m : Fin (j + 1)) :
    (∫ t : ℝ, (1 - t) *
      (heatRightRadauOrthogonalPolynomial_internal j).eval t * t ^ m.val
        ∂(volume.restrict (Ioo 0 1))) = 0 := by
  simp_rw [heatRightRadauOrthogonalPolynomial_eval_internal]
  exact heatRightRadauOrthogonalCoeff_orthogonal_internal j m

end SpaceTimeOptimality.Optimality
