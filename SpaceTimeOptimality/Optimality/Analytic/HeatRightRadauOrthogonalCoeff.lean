module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeffWellDefined

/-! The unique coefficient vector of the unit right-Radau interior polynomial. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

noncomputable def heatRightRadauOrthogonalCoeff_internal (j : ℕ) :
    Fin (j + 1) → ℝ :=
  Classical.choose (heatRightRadauOrthogonalCoeff_existsUnique j)

end SpaceTimeOptimality.Optimality
