module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauUnitRuleCharacterization

/-! Complete characterization of the ordered unit right-Radau rule. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- A candidate pair is the selected unit rule exactly when its interior
nodes are ordered roots of the monic factor and its weights integrate every
scalar polynomial below the node count. Full nodes are `Fin.snoc x.1 1`. -/
theorem heatRightRadau_unit_rule_iff :
    ∀ (j : ℕ) (x : (Fin (j + 1) → ℝ) × (Fin (j + 2) → ℝ)),
      x = heatRightRadauUnitRule_internal j ↔
        StrictMono x.1 ∧
        (∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧
          (heatRightRadauOrthogonalPolynomial_internal j).eval (x.1 i) = 0) ∧
        (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
          (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
            ∑ i : Fin (j + 2), x.2 i *
              q.eval ((Fin.snoc x.1 1 : Fin (j + 2) → ℝ) i)) :=

by exact SpaceTimeOptimality.Optimality.Provider.heatRightRadau_unit_rule_iff

end SpaceTimeOptimality.Optimality

