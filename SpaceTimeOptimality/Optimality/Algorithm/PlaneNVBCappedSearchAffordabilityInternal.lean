module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchInitializedGuardsInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchFinitePrice
import Lean.Elab.Tactic.Omega

/-! Strict comparator affordability excludes actual skip and cap endpoints. -/

public section

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBCappedSearchState

/-- The actual price times its positive budget is the fixed squared target. -/
theorem price_mul_budget
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (state : PlaneNVBCappedSearchState a) (target : {t : NNReal // 0 < t}) :
    state.price target * (state.budget.val : NNReal) = target.val ^ 2 := by
  exact div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr state.budget.property))

end PlaneNVBCappedSearchState

namespace PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
variable {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

/-- A strictly affordable comparator excludes an actual initialized skip.
The strict bound is a local comparator condition, supplied later by physical
comparison; it is not a new premise of instance optimality. -/
theorem not_skipped_of_strict_comparator_affordability
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (affordable :
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
          last.price target * (last.budget.val : NNReal)) :
    last.stage ≠ .skipped := by
  intro skipped
  have guard := skip_guard_of_initialized_history initialBudget last history skipped
  have bound : last.budget.val ≤ floor.val.cells.toFinset.card + length := by omega
  have lower : last.price target * (last.budget.val : NNReal) ≤
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) zero_le
  exact (not_lt_of_ge (lower.trans (le_add_of_nonneg_left zero_le))) affordable

/-- A strictly affordable independent comparator path excludes every actual
initialized cap, including histories with earlier doubled-budget resumptions. -/
theorem not_capped_of_strict_comparator_affordability
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ))
    (affordable :
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
          last.price target * (last.budget.val : NNReal)) :
    ¬ ∃ (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf),
      last.stage = .capped s mark := by
  rintro ⟨s, mark, capped⟩
  have guard := cap_guard_of_initialized_history initialBudget last s mark history capped
  have bound : last.budget.val ≤ s.cost := by omega
  have comparison := finite_price_comparison floor w target subadditive initialBudget
    last s history (Or.inr (Or.inr (Or.inl ⟨mark, capped⟩)))
    length comparator start steps
  have lower : last.price target * (last.budget.val : NNReal) ≤
      last.price target * (s.cost : NNReal) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) zero_le
  exact (not_lt_of_ge (lower.trans comparison)) affordable

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
