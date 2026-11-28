module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualNodesLowExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleUniqueInternal

/-! Provider proof that the ordered unit right-Radau low-degree rule is unique. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality.Provider

theorem heatRightRadau_unit_rule_wellDefined (j : ℕ) :
    ∃! x : (Fin (j + 1) → ℝ) × (Fin (j + 2) → ℝ),
      StrictMono x.1 ∧
      (∀ i, 0 < x.1 i ∧ x.1 i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (x.1 i) = 0) ∧
      (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin (j + 2), x.2 i *
            q.eval ((Fin.snoc x.1 1 : Fin (j + 2) → ℝ) i)) := by
  obtain ⟨ri, r, ω, hmono, hr, hroot, hexact⟩ :=
    heatRightRadau_actual_nodes_low_exact_internal j
  refine ⟨(ri, ω), ⟨hmono, hroot, ?_⟩, ?_⟩
  · simpa only [hr] using hexact
  · rintro ⟨ri', ω'⟩ ⟨hmono', hroot', hexact'⟩
    have h := heatRightRadau_unit_rule_unique_internal
      j ri ri' ω ω' hmono hmono' hroot hroot'
      (by simpa only [hr] using hexact) hexact'
    exact Prod.ext h.1.symm h.2.2.symm

end SpaceTimeOptimality.Optimality.Provider
