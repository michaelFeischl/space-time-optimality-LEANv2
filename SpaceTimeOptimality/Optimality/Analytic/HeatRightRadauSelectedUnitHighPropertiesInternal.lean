module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleCharacterization

@[expose] public section

open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_selected_unit_high_properties_internal (j : ℕ)
  (hRadauUnitHighExact :
    ∀ (j : ℕ) (ri : Fin (j + 1) → ℝ) (r ω : Fin (j + 2) → ℝ)
      (hri : StrictMono ri)
      (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (ri i) = 0)
      (hr : r = Fin.snoc ri 1)
      (hω : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
          ∑ i : Fin (j + 2), ω i * q.eval (r i)),
      ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
          ∑ i : Fin (j + 2), ω i * q.eval (r i))
  (hRadauUnitWeightPos :
    ∀ (j : ℕ) (ri : Fin (j + 1) → ℝ) (r ω : Fin (j + 2) → ℝ)
      (hri : StrictMono ri)
      (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (ri i) = 0)
      (hr : r = Fin.snoc ri 1)
      (hω : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
          ∑ i : Fin (j + 2), ω i * q.eval (r i)),
      ∀ i : Fin (j + 2), 0 < ω i)
  (hRadauUnitEndpointWeight :
    ∀ (j : ℕ) (ri : Fin (j + 1) → ℝ) (r ω : Fin (j + 2) → ℝ)
      (hri : StrictMono ri)
      (hroots : ∀ i, 0 < ri i ∧ ri i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (ri i) = 0)
      (hr : r = Fin.snoc ri 1)
      (hω : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
          ∑ i : Fin (j + 2), ω i * q.eval (r i)),
      ω (Fin.last (j + 1)) = 1 / ((j + 2 : ℕ) : ℝ)^2) :
    let U := heatRightRadauUnitRule_internal j
    let r₀ : Fin (j + 2) → ℝ := Fin.snoc U.1 1
    (∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Set.Ioo 0 1))) =
        ∑ i : Fin (j + 2), U.2 i * q.eval (r₀ i)) ∧
    (∀ i : Fin (j + 2), 0 < U.2 i) ∧
    U.2 (Fin.last (j + 1)) = 1 / ((j + 2 : ℕ) : ℝ)^2

 := by
  dsimp
  let U := heatRightRadauUnitRule_internal j
  have hU := (heatRightRadau_unit_rule_iff j U).mp rfl
  rcases hU with ⟨hri, hroots, hω⟩
  exact ⟨hRadauUnitHighExact j U.1 (Fin.snoc U.1 1) U.2 hri hroots rfl hω,
    hRadauUnitWeightPos j U.1 (Fin.snoc U.1 1) U.2 hri hroots rfl hω,
    hRadauUnitEndpointWeight j U.1 (Fin.snoc U.1 1) U.2 hri hroots rfl hω⟩

end SpaceTimeOptimality.Optimality
