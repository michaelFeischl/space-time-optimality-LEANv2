module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Ring

/-!
The current retained guard comes from the actual incoming event. Summing its
scalar consequence bounds the leaf error by price times leaf count plus
weighted penalty, including zero weights.
-/

public section

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

namespace PlaneNVBCappedSearchMemory

/-- A stopped live leaf is controlled by its own weighted penalty. -/
theorem weight_le_of_priority_le (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (n : s.LiveLeaf) (β : NNReal)
    (stopped : s.priority w n ≤ β) :
    w n.val ≤ β * (1 + w n.val * s.penalty n) := by
  by_cases positive : 0 < w n.val
  · have denominator : 0 < s.penalty n + (w n.val)⁻¹ :=
      add_pos_of_nonneg_of_pos zero_le (inv_pos.mpr positive)
    have h := (inv_le_iff_one_le_mul₀ denominator).mp
      (show (s.penalty n + (w n.val)⁻¹)⁻¹ ≤ β by
        simpa only [priority, ite_eq_left positive] using stopped)
    calc
      w n.val = w n.val * 1 := (mul_one _).symm
      _ ≤ w n.val * (β * (s.penalty n + (w n.val)⁻¹)) :=
        mul_le_mul_of_nonneg_left h zero_le
      _ = β * (w n.val * s.penalty n + w n.val * (w n.val)⁻¹) := by ring
      _ = β * (1 + w n.val * s.penalty n) := by
        rw [mul_inv_cancel₀ (ne_of_gt positive)]
        ring
  · have zero : w n.val = 0 := le_antisymm (le_of_not_gt positive) zero_le
    rw [zero]
    exact zero_le

/-- Sum the stopped scalar inequality over the literal finite leaf list. -/
theorem leaf_error_le_of_stopped (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (β : NNReal)
    (stopped : ∀ n : s.LiveLeaf, s.priority w n ≤ β) :
    (∑ i : Fin s.mesh.val.leafNodes.length, w (s.mesh.val.leafNodes.get i)) ≤
      β * ((s.mesh.val.leafNodes.length : NNReal) +
        ∑ i : Fin s.mesh.val.leafNodes.length,
          w (s.mesh.val.leafNodes.get i) *
            s.penalty ⟨s.mesh.val.leafNodes.get i, List.get_mem _ i⟩) := by
  classical
  calc
    _ ≤ ∑ i : Fin s.mesh.val.leafNodes.length,
        β * (1 + w (s.mesh.val.leafNodes.get i) *
          s.penalty ⟨s.mesh.val.leafNodes.get i, List.get_mem _ i⟩) := by
      apply Finset.sum_le_sum
      intro i _
      exact s.weight_le_of_priority_le w
        ⟨s.mesh.val.leafNodes.get i, List.get_mem _ i⟩ β (stopped _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]

end PlaneNVBCappedSearchMemory

namespace PlaneNVBCappedSearchEvent

/-- An event entering a retained state supplies its guard at the current price. -/
theorem stopped_of_retained_event
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}} {before : PlaneNVBCappedSearchState a}
    {action : PlaneNVBCappedSearchAction r} {budget : {b : ℕ // 0 < b}}
    {s : PlaneNVBCappedSearchMemory a}
    (event : PlaneNVBCappedSearchEvent floor w target before action
      ⟨budget, .retained s⟩) :
    ∀ n : s.LiveLeaf, s.priority w n ≤
      (PlaneNVBCappedSearchState.mk budget (.retained s)).price target := by
  cases event with
  | retain _ _ stopped => exact stopped

/-- A finite initialized retained history has a final retain event; an earlier
retain followed by a resumed lower price does not suffice. -/
theorem stopped_of_retained_history
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    (initialBudget budget : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨budget, .retained s⟩) :
    ∀ n : s.LiveLeaf, s.priority w n ≤
      (PlaneNVBCappedSearchState.mk budget (.retained s)).price target := by
  cases history with
  | tail _ edge =>
      obtain ⟨action, event⟩ := edge
      exact stopped_of_retained_event event

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
