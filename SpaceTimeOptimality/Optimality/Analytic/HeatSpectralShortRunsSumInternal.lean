module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite reindexing for the actual maximal short-run assembly. -/

public section
namespace SpaceTimeOptimality.Optimality

/-- Reindex one nonempty physical-index block without multiplying its cost by
its number of members. -/
theorem heatSpectral_run_interval_sum_internal {N l r : ℕ}
    (hlr : l < r) (hrN : r ≤ N) (F : Fin N → ℝ) :
    (∑ q : Fin (r-l), F ⟨l+q.val, by omega⟩) =
      ∑ i : Fin N, if l ≤ i.val ∧ i.val < r then F i else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun q _ => (⟨l+q.val, by omega⟩ : Fin N))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> omega
  · intro q hq t ht h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp at this
    omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val-l, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp
    omega
  · intro q hq
    rfl

/-- A genuine uniquely covering family counts each selected index once. -/
theorem heatSpectral_run_cover_sum_internal {N : ℕ} (short : Fin N → Prop) [DecidablePred short]
    (runs : Finset (ℕ × ℕ))
    (hinside : ∀ r ∈ runs, ∀ i : Fin N, r.1 ≤ i.val → i.val < r.2 → short i)
    (hcover : ∀ i : Fin N, short i ↔
      ∃! r : ℕ × ℕ, r ∈ runs ∧ r.1 ≤ i.val ∧ i.val < r.2)
    (F : Fin N → ℝ) :
    (∑ i : Fin N, if short i then F i else 0) =
      ∑ r : {r : ℕ × ℕ // r ∈ runs},
        ∑ i : Fin N, if r.val.1 ≤ i.val ∧ i.val < r.val.2 then F i else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hs : short i
  · obtain ⟨r, ⟨hr, hl, hu⟩, huniq⟩ := (hcover i).mp hs
    rw [ite_eq_left hs]
    symm
    rw [Finset.sum_eq_single (⟨r, hr⟩ : {r : ℕ × ℕ // r ∈ runs})]
    · exact ite_eq_left ⟨hl, hu⟩
    · intro s hmem hne
      have hnot : ¬ (s.val.1 ≤ i.val ∧ i.val < s.val.2) := by
        intro h
        have heq := huniq s.val ⟨s.property, h.1, h.2⟩
        exact hne (Subtype.ext heq)
      exact ite_eq_right hnot
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [ite_eq_right hs]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    exact ite_eq_right (fun h => hs (hinside r.val r.property i h.1 h.2))

end SpaceTimeOptimality.Optimality
