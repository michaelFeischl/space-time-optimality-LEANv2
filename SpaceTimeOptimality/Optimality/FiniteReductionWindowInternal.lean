module

public import SpaceTimeOptimality.Optimality.UniformReductionWindowInternal

/-! A uniform reduction bound for a finite prefix of a stopped nested
refinement run. Only measurements inside the given prefix are required. -/

public section

open Filter Topology

namespace SpaceTimeOptimality.Optimality

/-- Every prefix with N + 1 transitions and the specified local recurrence
and single A3 block has a reduced value. N precedes both sequences. -/
theorem exists_uniform_finite_reduction_window_of_sublinear
    (a B rate : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hB : 0 ≤ B) (hrate : 0 < rate)
    (c : ℕ → ℝ) (hc : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ η D : ℕ → ℝ, (∀ i ≤ N + 1, 0 ≤ η i) →
      (∀ i ≤ N, η (i + 1) ^ 2 ≤ a * η i ^ 2 + B * D i ^ 2) →
      (∑ i ∈ Finset.range (N + 1), D i ^ 2) ≤ c N * η 0 ^ 2 →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ N + 1 ∧ η i ≤ rate * η 0 := by
  obtain ⟨N,hcoeff⟩ := exists_reduction_window_coefficient_of_sublinear a B rate ha' hrate c hc
  refine ⟨N,?_⟩
  intro η D hη hrec hwin
  let E i := if i ≤ N + 1 then (η i) ^ 2 else 0
  have hE i : 0 ≤ E i := by dsimp only [E]; split <;> positivity
  have hstep i : E (i + 1) ≤ a * E i + B * D i ^ 2 := by
    by_cases hi : i ≤ N
    · simpa only [E,if_pos (show i + 1 ≤ N + 1 by omega),if_pos (show i ≤ N + 1 by omega)] using hrec i hi
    · rw [show E (i + 1)=0 from if_neg (by omega)]
      exact add_nonneg (mul_nonneg ha (hE i)) (mul_nonneg hB (sq_nonneg _))
  have hzero : E 0=η 0 ^ 2 := if_pos (Nat.zero_le _)
  obtain ⟨i,hi,hiL,hred⟩ := exists_reduced_energy_in_window E D 0 (N + 1)
    a B (c N) (rate ^ 2) (Nat.succ_pos _) ha ha' hB hE hstep
    (by simpa only [Nat.zero_add,hzero] using hwin) hcoeff
  rw [Nat.zero_add,hzero,show E i=η i ^ 2 from if_pos hiL,← mul_pow] at hred
  exact ⟨i,hi,hiL,(sq_le_sq₀ (hη i hiL) (mul_nonneg hrate.le (hη 0 (Nat.zero_le _)))).mp hred⟩

end SpaceTimeOptimality.Optimality
