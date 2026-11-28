module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrderedInteriorRootsInternal
public import Mathlib.Order.WellFounded

/-!
# Uniqueness of ordered interior roots of the right-Radau factor

The monic factor has degree `j + 1`. Any strictly increasing vector of that
many roots exhausts its root multiset, hence fixes the order uniquely.
-/

@[expose] public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauOrderedInteriorRoots_unique_internal
    (j : ℕ) (r s : Fin (j + 1) → ℝ)
    (hrMono : StrictMono r) (hsMono : StrictMono s)
    (hr : ∀ i, 0 < r i ∧ r i < 1 ∧
      (heatRightRadauOrthogonalPolynomial_internal j).eval (r i) = 0)
    (hs : ∀ i, 0 < s i ∧ s i < 1 ∧
      (heatRightRadauOrthogonalPolynomial_internal j).eval (s i) = 0) :
    r = s := by
  classical
  let p := heatRightRadauOrthogonalPolynomial_internal j
  have hpNe : p ≠ 0 := (heatRightRadauOrthogonalPolynomial_monic_internal j).ne_zero
  have hDegree : p.natDegree = j + 1 :=
    heatRightRadauOrthogonalPolynomial_degree_internal j
  have hRoots (v : Fin (j + 1) → ℝ) (hvMono : StrictMono v)
      (hv : ∀ i, p.eval (v i) = 0) :
      p.roots = (Finset.univ.image v).val := by
    apply p.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hv i
    · rw [hDegree, Finset.card_image_of_injective _ hvMono.injective]
      simp
    · exact hpNe
  have hrRoots : p.roots = (Finset.univ.image r).val :=
    hRoots r hrMono (fun i => (hr i).2.2)
  have hsRoots : p.roots = (Finset.univ.image s).val :=
    hRoots s hsMono (fun i => (hs i).2.2)
  have hRange : Set.range r = Set.range s := by
    apply Set.ext
    intro x
    have himage : x ∈ Finset.univ.image r ↔ x ∈ Finset.univ.image s := by
      exact Finset.ext_iff.mp (Finset.val_injective (hrRoots.symm.trans hsRoots)) x
    simpa using himage
  exact (hrMono.range_inj_of_wellFoundedLT hsMono).mp hRange

end SpaceTimeOptimality.Optimality
