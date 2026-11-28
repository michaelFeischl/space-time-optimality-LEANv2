module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchFinitePrice
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchPenaltyInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLeafGrowthInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchStoppingInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Retained finite-price comparison from actual history accounting and stopping. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- Scalar assembly of the proved accounting and stopping estimates. -/
private theorem retained_scalar_bound (P n W β E A : NNReal)
    (accounting : P + n ≤ 3 * W) (stopped : E ≤ β * (n + P))
    (comparison : β * W ≤ A) : E + β * W ≤ 4 * A := by
  have error : E ≤ 3 * (β * W) := by
    calc
      E ≤ β * (n + P) := stopped
      _ = β * (P + n) := by rw [add_comm n P]
      _ ≤ β * (3 * W) := mul_le_mul_of_nonneg_left accounting zero_le
      _ = 3 * (β * W) := by ring
  calc
    E + β * W ≤ 3 * (β * W) + β * W := add_le_add error le_rfl
    _ = 4 * (β * W) := by ring
    _ ≤ 4 * A := mul_le_mul_of_nonneg_left comparison zero_le

/-- Exact retained comparison. All accounting and stopping premises are derived
from the supplied initialized history inside the proof. -/
private theorem retained_price_comparison_core
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (initialBudget budget : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨budget, .retained s⟩)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ)) :
    (∑ i : Fin s.mesh.val.leafNodes.length,
      w (s.mesh.val.leafNodes.get i)) +
        (PlaneNVBCappedSearchState.mk budget (.retained s)).price target *
          (s.cost : NNReal) ≤
      4 * ((∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
          w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        (PlaneNVBCappedSearchState.mk budget (.retained s)).price target *
          ((floor.val.cells.toFinset.card + length : ℕ) : NNReal)) := by
  classical
  let β := (PlaneNVBCappedSearchState.mk budget (.retained s)).price target
  let Q (m : PlaneNVBCappedSearchMemory a) : Prop :=
    m.weightedPenalty w + (m.mesh.val.leafNodes.length : NNReal) ≤ 3 * (m.cost : NNReal)
  have initial : Q ⟨floor, fun _ => 0, floor.val.cells.toFinset.card⟩ := by
    let m : PlaneNVBCappedSearchMemory a :=
      ⟨floor, fun _ => 0, floor.val.cells.toFinset.card⟩
    have zero : m.weightedPenalty w = 0 :=
      m.weightedPenalty_of_penalty_zero w (fun _ => rfl)
    change m.weightedPenalty w + (floor.val.leafNodes.length : NNReal) ≤
      3 * (floor.val.cells.toFinset.card : NNReal)
    rw [zero, zero_add, floor.physical_cells_card_eq_leafNodes_length]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have execute : ∀ (B : {b : ℕ // 0 < b}) (m u : PlaneNVBCappedSearchMemory a)
      (mark terminal : m.LiveLeaf),
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked m mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩ →
      Q m → 0 < w mark.val → β < m.priority w mark → Q u := by
    intro B m u mark terminal event previous positive _active
    generalize haction : PlaneNVBCappedSearchAction.execute mark.val terminal.val = action
      at event
    cases event with
    | execute B m u mark terminal fits descent matched split penalties cost =>
      have previousBound :
          m.weightedPenalty w + (m.mesh.val.leafNodes.length : NNReal) ≤
            3 * (m.cost : NNReal) := previous
      have penalty := m.weightedPenalty_execute_le u w mark terminal
        subadditive split penalties positive
      have growth := PlaneNVBCappedSearchMemory.leafNodes_length_split_le_two
        uniformPatchBound m u terminal matched split
      have count : (u.mesh.val.leafNodes.length : NNReal) ≤
          (m.mesh.val.leafNodes.length : NNReal) + 2 := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (Nat.cast_le (α := NNReal)).mpr growth
      change u.weightedPenalty w + (u.mesh.val.leafNodes.length : NNReal) ≤
        3 * (u.cost : NNReal)
      calc
        _ ≤ (m.weightedPenalty w + 1) +
            ((m.mesh.val.leafNodes.length : NNReal) + 2) := add_le_add penalty count
        _ = (m.weightedPenalty w + (m.mesh.val.leafNodes.length : NNReal)) + 3 := by ring
        _ ≤ 3 * (m.cost : NNReal) + 3 := add_le_add previousBound (le_refl (3 : NNReal))
        _ = 3 * (u.cost : NNReal) := by rw [cost, Nat.cast_add, Nat.cast_one]; ring
  have accounting : Q s := PlaneNVBCappedSearchEvent.memory_invariant_of_history
    Q β initial execute initialBudget ⟨budget, .retained s⟩ s history
    (Or.inr (Or.inr (Or.inr rfl))) le_rfl
  have stopped := PlaneNVBCappedSearchEvent.stopped_of_retained_history
    initialBudget budget s history
  have scalarSum := s.leaf_error_le_of_stopped w β stopped
  change (∑ i : Fin s.mesh.val.leafNodes.length,
      w (s.mesh.val.leafNodes.get i)) ≤
    β * ((s.mesh.val.leafNodes.length : NNReal) + s.weightedPenalty w) at scalarSum
  have comparison := PlaneNVBCappedSearchEvent.finite_price_comparison
    floor w target subadditive initialBudget ⟨budget, .retained s⟩ s history
    (Or.inr (Or.inr (Or.inr rfl))) length comparator start steps
  exact retained_scalar_bound (s.weightedPenalty w)
    (s.mesh.val.leafNodes.length : NNReal) (s.cost : NNReal) β
    (∑ i : Fin s.mesh.val.leafNodes.length, w (s.mesh.val.leafNodes.get i))
    ((∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
      w ((comparator (Fin.last length)).val.leafNodes.get i)) +
      β * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal))
    accounting scalarSum comparison

/-- The registered provider forwards the theorem's local data and proofs.
Default proof arguments are discharged only from those existing hypotheses. -/
theorem planeNVBCappedSearchRetainedPrice
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2 := by assumption)
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z := by assumption)
    {initialBudget budget : {b : ℕ // 0 < b}}
    {s : PlaneNVBCappedSearchMemory a}
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨budget, .retained s⟩ := by assumption)
    {length : ℕ} {comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a}
    (start : comparator 0 = floor := by assumption)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ) := by assumption) :
    (∑ i : Fin s.mesh.val.leafNodes.length,
      w (s.mesh.val.leafNodes.get i)) +
        (PlaneNVBCappedSearchState.mk budget (.retained s)).price target *
          (s.cost : NNReal) ≤
      4 * ((∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
          w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        (PlaneNVBCappedSearchState.mk budget (.retained s)).price target *
          ((floor.val.cells.toFinset.card + length : ℕ) : NNReal)) :=
  retained_price_comparison_core uniformPatchBound floor w target subadditive
    initialBudget budget s history length comparator start steps

end SpaceTimeOptimality.Optimality.Provider
