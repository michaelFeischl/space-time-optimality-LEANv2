module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauWeightedPolySquareInternal

/-!
# No repeated real factor in the weighted orthogonal polynomial

Orthogonality against the quotient by a square factor would force a strictly
positive weighted square integral to vanish.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrthogonalPolynomial_no_square_factor_internal
    (j : ℕ) (r : ℝ) :
    ¬ (X - C r : ℝ[X]) ^ 2 ∣ heatRightRadauOrthogonalPolynomial_internal j := by
  intro hdiv
  obtain ⟨u, hu⟩ := hdiv
  let p := heatRightRadauOrthogonalPolynomial_internal j
  have hpMonic : p.Monic := heatRightRadauOrthogonalPolynomial_monic_internal j
  have huNe : u ≠ 0 := by
    intro hzero
    have hpzero : p = 0 := by simpa [hzero] using hu
    exact hpMonic.ne_zero hpzero
  have hsqMonic : ((X - C r : ℝ[X]) ^ 2).Monic :=
    (monic_X_sub_C r).pow 2
  have hdegree : j + 1 = 2 + u.natDegree := by
    calc
      j + 1 = p.natDegree := (heatRightRadauOrthogonalPolynomial_degree_internal j).symm
      _ = (((X - C r : ℝ[X]) ^ 2) * u).natDegree := by rw [← hu]
      _ = 2 + u.natDegree := by
        rw [hsqMonic.natDegree_mul' huNe]
        simp
  have huDegree : u.natDegree ≤ j := by omega
  have horth := heatRightRadauOrthogonalPolynomial_test_internal j u huDegree
  have hqNe : (X - C r : ℝ[X]) * u ≠ 0 :=
    mul_ne_zero (monic_X_sub_C r).ne_zero huNe
  have hpos := heatRightRadauWeightedPolySquare_pos_internal
    ((X - C r : ℝ[X]) * u) hqNe
  have hpoint (t : ℝ) :
      (1 - t) * p.eval t * u.eval t =
        (1 - t) * (((X - C r : ℝ[X]) * u).eval t) ^ 2 := by
    have hpEq : p = (X - C r : ℝ[X]) ^ 2 * u := hu
    rw [hpEq]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have hzero : (∫ t : ℝ,
      (1 - t) * (((X - C r : ℝ[X]) * u).eval t) ^ 2
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
    calc
      _ = ∫ t : ℝ, (1 - t) * p.eval t * u.eval t
          ∂(volume.restrict (Ioo 0 1)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => (hpoint t).symm)
      _ = 0 := horth
  exact (ne_of_gt hpos) hzero

end SpaceTimeOptimality.Optimality
