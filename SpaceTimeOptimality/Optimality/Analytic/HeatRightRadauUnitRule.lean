module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleWellDefined

/-! The unique ordered unit right-Radau low-degree node and weight pair. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

noncomputable def heatRightRadauUnitRule_internal (j : ℕ) :
    (Fin (j + 1) → ℝ) × (Fin (j + 2) → ℝ) :=
  Classical.choose (heatRightRadau_unit_rule_wellDefined j)

end SpaceTimeOptimality.Optimality
