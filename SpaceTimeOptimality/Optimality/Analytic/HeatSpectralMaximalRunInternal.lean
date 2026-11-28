module

public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Find

/-! Maximal consecutive short runs of time slabs, with exclusive right endpoints. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Every short slab belongs to a unique maximal nonempty consecutive short
run. Existing neighbors of the run are nonshort; boundary runs require no
invented neighbor. -/
theorem heatSpectralShortRun_existsUnique_bounds_internal
    {n : ℕ} (short : Fin n → Prop) (i : Fin n) (hi : short i) :
    ∃! bounds : ℕ × ℕ,
      bounds.1 ≤ i.val ∧ i.val < bounds.2 ∧ bounds.2 ≤ n ∧
      (∀ j : Fin n, bounds.1 ≤ j.val → j.val < bounds.2 → short j) ∧
      (∀ j : Fin n, j.val + 1 = bounds.1 → ¬ short j) ∧
      (∀ j : Fin n, j.val = bounds.2 → ¬ short j) := by
  classical
  have hexLeft : ∃ l : ℕ, l ≤ i.val ∧
      ∀ j : Fin n, l ≤ j.val → j.val ≤ i.val → short j := by
    refine ⟨i.val, le_rfl, ?_⟩
    intro j hji hij
    have : j = i := Fin.ext (by omega)
    simpa only [this] using hi
  let l := Nat.find hexLeft
  have hl := Nat.find_spec hexLeft
  change l ≤ i.val ∧ _ at hl
  have hprev : ∀ j : Fin n, j.val + 1 = l → ¬ short j := by
    intro j hj hshort
    have hminimal := Nat.find_min hexLeft (show j.val < l by omega)
    apply hminimal
    refine ⟨by omega, ?_⟩
    intro q hjq hqi
    by_cases heq : q.val = j.val
    · have : q = j := Fin.ext heq
      simpa only [this] using hshort
    · exact hl.2 q (by omega) hqi
  have hexRight : ∃ r : ℕ, i.val < r ∧
      (r = n ∨ ∃ j : Fin n, j.val = r ∧ ¬ short j) :=
    ⟨n, i.isLt, Or.inl rfl⟩
  let r := Nat.find hexRight
  have hr := Nat.find_spec hexRight
  change i.val < r ∧ _ at hr
  have hrn : r ≤ n := Nat.find_min' hexRight ⟨i.isLt, Or.inl rfl⟩
  have hnext : ∀ j : Fin n, j.val = r → ¬ short j := by
    intro j hj
    rcases hr.2 with hend | ⟨q, hq, hnon⟩
    · have := j.isLt
      omega
    · have : j = q := Fin.ext (by omega)
      simpa only [this] using hnon
  have hall : ∀ j : Fin n, l ≤ j.val → j.val < r → short j := by
    intro j hlj hjr
    by_cases hji : j.val ≤ i.val
    · exact hl.2 j hlj hji
    · by_contra hnon
      exact Nat.find_min hexRight hjr ⟨by omega, Or.inr ⟨j, rfl, hnon⟩⟩
  refine ⟨(l, r), ⟨hl.1, hr.1, hrn, hall, hprev, hnext⟩, ?_⟩
  rintro ⟨l', r'⟩ ⟨hli', hir', hrn', hall', hprev', hnext'⟩
  have hll : l = l' := by
    rcases lt_trichotomy l l' with hlt | heq | hgt
    · let j : Fin n := ⟨l' - 1, by omega⟩
      exact False.elim (hprev' j (by dsimp [j]; omega)
        (hall j (by dsimp [j]; omega) (by dsimp [j]; omega)))
    · exact heq
    · let j : Fin n := ⟨l - 1, by omega⟩
      exact False.elim (hprev j (by dsimp [j]; omega)
        (hall' j (by dsimp [j]; omega) (by dsimp [j]; omega)))
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · let j : Fin n := ⟨r, by omega⟩
      exact False.elim (hnext j rfl (hall' j (by dsimp [j]; omega) hlt))
    · exact heq
    · let j : Fin n := ⟨r', by omega⟩
      exact False.elim (hnext' j rfl (hall j (by dsimp [j]; omega) hgt))
  exact Prod.ext hll.symm hrr.symm

end SpaceTimeOptimality.Optimality
