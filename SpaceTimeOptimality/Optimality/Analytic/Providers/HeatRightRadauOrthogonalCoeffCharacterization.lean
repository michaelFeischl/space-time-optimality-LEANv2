module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeff

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality.Provider

/-- The selected correction vector is exactly the unique vector orthogonal
to all scalar tests of degree at most `j` for the weight `1-t`. -/
theorem heatRightRadauOrthogonalCoeff_iff (j : ℕ)
    (c : Fin (j + 1) → ℝ) :
    (∀ q : ℝ[X], q.natDegree ≤ j →
      (∫ t : ℝ, (1 - t) *
        (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
        ∂(volume.restrict (Ioo 0 1))) = 0) ↔
      c = heatRightRadauOrthogonalCoeff_internal j := by
  have h := Classical.choose_spec (heatRightRadauOrthogonalCoeff_existsUnique j)
  constructor
  · intro hc
    exact h.2 c hc
  · intro hc
    subst c
    exact h.1

end SpaceTimeOptimality.Optimality.Provider
