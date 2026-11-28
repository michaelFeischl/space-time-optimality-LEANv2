module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetentionInternal
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! A strict comparator-error margin gives a sufficient current local budget. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A fixed positive error margin absorbs any fixed natural comparison cost
at all sufficiently large budgets. This is ordinary price algebra. -/
theorem exists_budget_strict_price_margin_internal
    (target error : NNReal) (cost : ℕ) (margin : error < target ^ 2) :
    ∃ threshold : ℕ, 0 < threshold ∧ ∀ budget : ℕ, threshold ≤ budget →
      error + (target ^ 2 / (budget : NNReal)) * (cost : NNReal) < target ^ 2 := by
  have marginR : (error : ℝ) < (target : ℝ) ^ 2 := by exact_mod_cast margin
  have positive : 0 < (target : ℝ) ^ 2 - error := sub_pos.mpr marginR
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((target : ℝ) ^ 2 * cost) / ((target : ℝ) ^ 2 - error))
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  intro budget large
  have nb : (n : ℝ) < budget := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) large)
  have budgetPos : 0 < (budget : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.succ_pos n) large)
  have numerator := (div_lt_iff₀ positive).mp (hn.trans nb)
  have correction : (target : ℝ) ^ 2 * cost / budget < (target : ℝ) ^ 2 - error :=
    (div_lt_iff₀ budgetPos).mpr (by simpa only [mul_comm] using numerator)
  have sum : (error : ℝ) + ((target : ℝ) ^ 2 / budget) * cost < (target : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div]
    linarith only [correction]
  exact_mod_cast sum

namespace PlaneNVBCappedSearchEvent

/-- A fixed comparator with strict error margin forces every initialized
terminal endpoint to be retained at every sufficiently large current budget.
The threshold is chosen before the history and all its maximizing choices. -/
theorem exists_budget_all_terminal_retained_of_comparator_margin_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ))
    (margin : (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
      w ((comparator (Fin.last length)).val.leafNodes.get i)) < target.val ^ 2) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a),
        threshold ≤ last.budget.val →
        Relation.ReflTransGen
          (fun before after : PlaneNVBCappedSearchState a =>
            ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
          ⟨initialBudget, .ready⟩ last →
        (¬ ∃ (action : PlaneNVBCappedSearchAction r)
          (next : PlaneNVBCappedSearchState a),
          last.budget = next.budget ∧
            PlaneNVBCappedSearchEvent floor w target last action next) →
        ∃ s : PlaneNVBCappedSearchMemory a, last.stage = .retained s := by
  obtain ⟨threshold, positive, bound⟩ := exists_budget_strict_price_margin_internal
    target.val _ (floor.val.cells.toFinset.card + length) margin
  refine ⟨threshold, positive, ?_⟩
  intro initialBudget last large history terminal
  apply retained_of_terminal_of_strict_comparator_affordability subadditive
    initialBudget last history length comparator start steps _ terminal
  rw [last.price_mul_budget target]
  exact bound last.budget.val large

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
