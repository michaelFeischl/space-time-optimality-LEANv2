module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauWeightedTestRootInternal

/-!
# Interior root of every low-degree quotient

Every nonzero polynomial factor of degree at most `j` is a valid orthogonality
test for the constructed degree-`j+1` right-Radau polynomial. Its quotient must
have an interior root. The factorization is proof-local data, not a new source
assumption about the Radau polynomial.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrthogonalPolynomial_quotient_root_internal
    (j : ℕ) (q s : ℝ[X])
    (hfactor : heatRightRadauOrthogonalPolynomial_internal j = q * s)
    (hq : q ≠ 0) (hqDegree : q.natDegree ≤ j) :
    ∃ t ∈ Ioo (0 : ℝ) 1, s.eval t = 0 := by
  have horth := heatRightRadauOrthogonalPolynomial_test_internal j q hqDegree
  have hzero : (∫ t : ℝ, (1 - t) * (q.eval t) ^ 2 * s.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
    calc
      _ = ∫ t : ℝ,
          (1 - t) * (heatRightRadauOrthogonalPolynomial_internal j).eval t * q.eval t
          ∂(volume.restrict (Ioo 0 1)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => by
            dsimp only
            rw [hfactor, eval_mul]
            ring)
      _ = 0 := horth
  exact heatRightRadauWeightedSquareTest_exists_root_internal q s hq hzero

end SpaceTimeOptimality.Optimality
