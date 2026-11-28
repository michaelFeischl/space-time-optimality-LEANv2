module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauLagrangeWeightsInternal

/-!
# Actual normalized right-Radau nodes and low-degree rule

The nodes are the already-proved ordered roots of the actual weighted
orthogonal polynomial followed by 1. The weights are the integrals of their
Lagrange basis and give exactness below the node count.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_actual_nodes_low_exact_internal (j : ℕ) :
    ∃ (ri : Fin (j + 1) → ℝ) (r ω : Fin (j + 2) → ℝ),
      StrictMono ri ∧
      r = Fin.snoc ri 1 ∧
      (∀ i, 0 < ri i ∧ ri i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (ri i) = 0) ∧
      (∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin (j + 2), ω i * q.eval (r i)) := by
  obtain ⟨ri, hmono, hroots⟩ :=
    heatRightRadauOrthogonalPolynomial_all_interior_roots_internal j
  let r : Fin (j + 2) → ℝ := Fin.snoc ri 1
  have hlastNot : (1 : ℝ) ∉ Set.range ri := by
    rintro ⟨i, hi⟩
    exact (ne_of_lt (hroots i).2.1) hi
  have hinj : Function.Injective r :=
    Fin.snoc_injective_of_injective hmono.injective hlastNot
  obtain ⟨ω, hexact⟩ := heatRightRadau_lagrange_weights_exact_internal r hinj
  exact ⟨ri, r, ω, hmono, rfl, hroots, hexact⟩

end SpaceTimeOptimality.Optimality
