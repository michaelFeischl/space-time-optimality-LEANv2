module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! The first doubled natural budget crossing an arbitrary real threshold.

This is ordinary arithmetic for the doubling loop of the plane NVB algorithm:
the threshold `K * #F` is real because the uniform constant `K` is real. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Some doubled budget `B0 * 2 ^ j` reaches the real threshold `T`, and `j` can be
chosen first: every earlier doubled budget lies strictly below `T`. -/
theorem exists_first_doubled_real_threshold_internal
    (B0 : ℕ) (T : ℝ) (hB0 : 0 < B0) :
    ∃ j : ℕ, T ≤ (B0 : ℝ) * 2 ^ j ∧
      ∀ i : ℕ, i < j → (B0 : ℝ) * 2 ^ i < T := by
  classical
  have positive : (0 : ℝ) < B0 := by exact_mod_cast hB0
  have reaches : ∃ j : ℕ, T ≤ (B0 : ℝ) * 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (B0 : ℝ)) one_lt_two
    exact ⟨n, ((div_lt_iff₀' positive).mp hn).le⟩
  refine ⟨Nat.find reaches, Nat.find_spec reaches, ?_⟩
  intro i earlier
  exact not_le.mp (Nat.find_min reaches earlier)

/-- Below a first crossing at a positive index, the crossing doubled budget is
strictly less than twice the real threshold. -/
theorem first_doubled_real_threshold_lt_twice_internal
    (B0 j : ℕ) (T : ℝ) (hj : 0 < j)
    (earlier : ∀ i : ℕ, i < j → (B0 : ℝ) * 2 ^ i < T) :
    (B0 : ℝ) * 2 ^ j < 2 * T := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have previous := earlier i (by omega)
  rw [show 0 + i + 1 = i + 1 by omega, pow_succ]
  linarith only [previous]

end SpaceTimeOptimality.Optimality
