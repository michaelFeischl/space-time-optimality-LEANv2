module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauInteriorRootCountInternal
public import Mathlib.Data.Finset.Sort

/-!
# All ordered interior roots for the right-Radau polynomial

The weighted orthogonality count fills the entire degree with real interior
roots; the no-square-factor theorem makes them distinct. The canonical order
is the finite-set order isomorphism.
-/

@[expose] public section

open Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrthogonalPolynomial_all_interior_roots_internal
    (j : ℕ) :
    ∃ r : Fin (j + 1) → ℝ,
      StrictMono r ∧
      (∀ i, 0 < r i ∧ r i < 1 ∧
        (heatRightRadauOrthogonalPolynomial_internal j).eval (r i) = 0) := by
  classical
  let p := heatRightRadauOrthogonalPolynomial_internal j
  let P : ℝ → Prop := fun r => r ∈ Ioo (0 : ℝ) 1
  let M : Multiset ℝ := p.roots.filter P
  have hpNe : p ≠ 0 := (heatRightRadauOrthogonalPolynomial_monic_internal j).ne_zero
  have hCountLower : j + 1 ≤ M.card :=
    heatRightRadauOrthogonalPolynomial_interior_root_count_internal j
  have hCountUpper : M.card ≤ j + 1 := by
    calc
      M.card ≤ p.roots.card := Multiset.card_le_card (Multiset.filter_le P p.roots)
      _ ≤ p.natDegree := p.card_roots'
      _ = j + 1 := heatRightRadauOrthogonalPolynomial_degree_internal j
  have hCount : M.card = j + 1 := Nat.le_antisymm hCountUpper hCountLower
  have hRootsNodup : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    rw [Polynomial.count_roots]
    exact (rootMultiplicity_le_iff hpNe x 1).mpr
      (heatRightRadauOrthogonalPolynomial_no_square_factor_internal j x)
  have hMNodup : M.Nodup := hRootsNodup.filter P
  let S : Finset ℝ := M.toFinset
  have hSCard : S.card = j + 1 := by
    calc
      S.card = M.card := Multiset.toFinset_card_of_nodup hMNodup
      _ = j + 1 := hCount
  let e : Fin (j + 1) ≃o S := S.orderIsoOfFin hSCard
  refine ⟨fun i => (e i : ℝ), ?_, ?_⟩
  · intro i k hik
    exact e.strictMono hik
  · intro i
    have him : (e i : ℝ) ∈ M := by
      simpa only [S, Multiset.mem_toFinset] using (e i).property
    have hrootmem := Multiset.mem_filter.mp him
    have heval : p.eval (e i : ℝ) = 0 :=
      (p.mem_roots hpNe).mp hrootmem.1
    exact ⟨hrootmem.2.1, hrootmem.2.2, heval⟩

end SpaceTimeOptimality.Optimality
