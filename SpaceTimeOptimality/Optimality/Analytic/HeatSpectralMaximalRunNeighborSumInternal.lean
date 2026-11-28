module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMaximalRunInternal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Each long slab is charged at most once as a left neighbor and at most
once as a right neighbor of the distinct maximal short runs. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A finite family of distinct actual maximal short runs charges every
outside slab at most twice. Maximality is the literal inside/neighbor condition;
disjointness, injectivity and the sum estimate are proved internally. -/
theorem heatSpectralMaximalRuns_neighbor_sum_le_internal
    {n : ℕ} (short : Fin n → Prop) (runs : Finset (ℕ × ℕ))
    (hruns : ∀ r ∈ runs, r.1 < r.2 ∧ r.2 ≤ n ∧
      (∀ j : Fin n, r.1 ≤ j.val → j.val < r.2 → short j) ∧
      (∀ j : Fin n, j.val + 1 = r.1 → ¬ short j) ∧
      (∀ j : Fin n, j.val = r.2 → ¬ short j))
    (E : ℕ → ℝ) (hE : ∀ j < n, 0 ≤ E j) :
    (∑ r ∈ runs, ((if 0 < r.1 then E (r.1 - 1) else 0) +
      (if r.2 < n then E r.2 else 0))) ≤ 2 * ∑ j ∈ Finset.range n, E j := by
  classical
  have left_inj : Set.InjOn (fun r : ℕ × ℕ => r.1 - 1)
      (runs.filter fun r => 0 < r.1) := by
    intro x hx y hy he
    change x.1 - 1 = y.1 - 1 at he
    obtain ⟨hx, hxpos⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hypos⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxlr, hxrn, hxin, hxleft, hxright⟩ := hruns x hx
    obtain ⟨hylr, hyrn, hyin, hyleft, hyright⟩ := hruns y hy
    have hleft : x.1 = y.1 := by omega
    have hright : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · let j : Fin n := ⟨x.2, by omega⟩
        exact False.elim (hxright j rfl (hyin j (by dsimp [j]; omega) h))
      · exact h
      · let j : Fin n := ⟨y.2, by omega⟩
        exact False.elim (hyright j rfl (hxin j (by dsimp [j]; omega) h))
    exact Prod.ext hleft hright
  have right_inj : Set.InjOn (fun r : ℕ × ℕ => r.2)
      (runs.filter fun r => r.2 < n) := by
    intro x hx y hy he
    change x.2 = y.2 at he
    have hx := (Finset.mem_filter.mp hx).1
    have hy := (Finset.mem_filter.mp hy).1
    obtain ⟨hxlr, hxrn, hxin, hxleft, hxright⟩ := hruns x hx
    obtain ⟨hylr, hyrn, hyin, hyleft, hyright⟩ := hruns y hy
    have hleft : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · let j : Fin n := ⟨y.1 - 1, by omega⟩
        exact False.elim (hyleft j (by dsimp [j]; omega)
          (hxin j (by dsimp [j]; omega) (by dsimp [j]; omega)))
      · exact h
      · let j : Fin n := ⟨x.1 - 1, by omega⟩
        exact False.elim (hxleft j (by dsimp [j]; omega)
          (hyin j (by dsimp [j]; omega) (by dsimp [j]; omega)))
    exact Prod.ext hleft he
  have hl : (∑ r ∈ runs, if 0 < r.1 then E (r.1 - 1) else 0) ≤
      ∑ j ∈ Finset.range n, E j := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_injOn (fun r : ℕ × ℕ => r.1 - 1) left_inj
    · intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hr, hpos⟩ := Finset.mem_filter.mp hr
      have h := hruns r hr
      exact Finset.mem_range.mpr (by omega)
    · intro r _
      exact le_rfl
    · intro j hj _
      exact hE j (Finset.mem_range.mp hj)
  have hr : (∑ r ∈ runs, if r.2 < n then E r.2 else 0) ≤
      ∑ j ∈ Finset.range n, E j := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_injOn (fun r : ℕ × ℕ => r.2) right_inj
    · intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r _
      exact le_rfl
    · intro j hj _
      exact hE j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib]
  exact (add_le_add hl hr).trans_eq (by ring)

end SpaceTimeOptimality.Optimality
