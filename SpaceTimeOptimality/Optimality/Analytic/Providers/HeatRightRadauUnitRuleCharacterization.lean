module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRule

/-! Provider proof of the complete unit right-Radau rule characterization. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality.Provider

theorem heatRightRadau_unit_rule_iff (j : ℕ)
    (x : (Fin (j + 1) → ℝ) × (Fin (j + 2) → ℝ)) :
    x = heatRightRadauUnitRule_internal j ↔
      StrictMono x.1 ∧
      (∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (x.1 i) = 0) ∧
      (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin (j + 2), x.2 i *
            q.eval ((Fin.snoc x.1 1 : Fin (j + 2) → ℝ) i)) := by
  have h := Classical.choose_spec (heatRightRadau_unit_rule_wellDefined j)
  constructor
  · intro hx
    subst x
    exact h.1
  · intro hx
    exact h.2 x hx

end SpaceTimeOptimality.Optimality.Provider
