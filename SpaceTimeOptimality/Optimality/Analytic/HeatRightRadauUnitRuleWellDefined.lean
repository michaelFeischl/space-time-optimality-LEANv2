module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauUnitRuleWellDefined

/-! Unique ordered unit right-Radau interior nodes and low-degree weights. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- For every temporal degree `k = j + 2 ≥ 2`, the monic unit interior
factor and low-degree interpolatory exactness determine one ordered node and
weight pair. The full nodes are `Fin.snoc x.1 1`. -/
theorem heatRightRadau_unit_rule_wellDefined :
    ∀ j : ℕ,
      ∃! x : (Fin (j + 1) → ℝ) × (Fin (j + 2) → ℝ),
        StrictMono x.1 ∧
        (∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧
          (heatRightRadauOrthogonalPolynomial_internal j).eval (x.1 i) = 0) ∧
        (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
            ∑ i : Fin (j + 2), x.2 i *
              q.eval ((Fin.snoc x.1 1 : Fin (j + 2) → ℝ) i)) :=

by exact SpaceTimeOptimality.Optimality.Provider.heatRightRadau_unit_rule_wellDefined

end SpaceTimeOptimality.Optimality

