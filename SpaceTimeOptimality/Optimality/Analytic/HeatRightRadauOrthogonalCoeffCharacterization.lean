module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeff
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauOrthogonalCoeffCharacterization

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The selected correction vector is exactly the unique vector orthogonal
to all scalar tests of degree at most `j` for the weight `1-t`. -/
theorem heatRightRadauOrthogonalCoeff_iff :
    ∀ (j : ℕ) (c : Fin (j + 1) → ℝ),
      (∀ q : ℝ[X], q.natDegree ≤ j →
        (∫ t : ℝ, (1 - t) *
          (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
          ∂(volume.restrict (Ioo 0 1))) = 0) ↔
        c = heatRightRadauOrthogonalCoeff_internal j :=

by exact SpaceTimeOptimality.Optimality.Provider.heatRightRadauOrthogonalCoeff_iff

end SpaceTimeOptimality.Optimality

