module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

public section

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

namespace PlaneNVBCappedSearchEvent

variable {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

/-- One local event keeps the budget or doubles it. -/
private theorem budget_eq_or_double_of_event
    {before after : PlaneNVBCappedSearchState a}
    {action : PlaneNVBCappedSearchAction r}
    (event : PlaneNVBCappedSearchEvent floor w target before action after) :
    after.budget.val = before.budget.val ∨
      after.budget.val = 2 * before.budget.val := by
  cases event <;> dsimp only <;> omega

/-- Along every finite legal local event history the budget is the starting
budget times a power of two. No initialization or success premise is used. -/
theorem budget_eq_mul_two_pow_of_history_internal
    {before after : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun old next : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target old action next)
      before after) :
    ∃ j : ℕ, after.budget.val = before.budget.val * 2 ^ j := by
  induction history with
  | refl => exact ⟨0, (Nat.mul_one _).symm⟩
  | tail _ edge ih =>
      obtain ⟨action, event⟩ := edge
      obtain ⟨j, hj⟩ := ih
      rcases budget_eq_or_double_of_event event with same | doubled
      · exact ⟨j, same.trans hj⟩
      · refine ⟨j + 1, ?_⟩
        rw [doubled, hj, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_left_comm]

end PlaneNVBCappedSearchEvent

/-- From a positive initial budget, some doubled budget first reaches any
natural threshold; all earlier doubled budgets lie strictly below it. -/
theorem exists_first_doubled_budget_internal
    (B0 N : ℕ) (hB0 : 0 < B0) :
    ∃ j : ℕ, N ≤ B0 * 2 ^ j ∧ ∀ i : ℕ, i < j → B0 * 2 ^ i < N := by
  classical
  have reach : ∃ j : ℕ, N ≤ B0 * 2 ^ j :=
    ⟨N, (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ hB0)⟩
  refine ⟨Nat.find reach, Nat.find_spec reach, fun i hi => ?_⟩
  exact Nat.lt_of_not_le (Nat.find_min reach hi)

/-- At a noninitial first crossing the doubled budget is below twice the
threshold. The input `earlier` is the minimality property of
`exists_first_doubled_budget_internal`. -/
theorem first_doubled_budget_lt_twice_threshold_internal
    (B0 N j : ℕ) (hj : 0 < j)
    (earlier : ∀ i : ℕ, i < j → B0 * 2 ^ i < N) :
    B0 * 2 ^ j < 2 * N := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have previous := earlier i (by omega)
  rw [Nat.zero_add, Nat.pow_succ, ← Nat.mul_assoc]
  omega

end SpaceTimeOptimality.Optimality
