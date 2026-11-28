module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchGeometryInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCreditInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPricedComparisonMassInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFixedPatchComparisonCountInternal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Finite planar price comparison by truncated credit and comparator-step counting. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- Exact assembly for the first price inequality. All activity and
counting invariants are derived inside the initialized event history. -/
private theorem finite_price_comparison_core
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (initialBudget : {b : ℕ // 0 < b})
    (last : PlaneNVBCappedSearchState a) (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (memory : last.stage = .running s ∨
      (∃ mark : s.LiveLeaf, last.stage = .marked s mark) ∨
      (∃ mark : s.LiveLeaf, last.stage = .capped s mark) ∨
      last.stage = .retained s)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ)) :
    last.price target * (s.cost : NNReal) ≤
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) := by
  classical
  have comparatorSteps := steps
  choose terminal leaf fixed splitComparator using comparatorSteps
  let S := comparator (Fin.last length)
  let A := S.val.pricedComparisonMassInternal w
  let β := last.price target
  let W₀ := floor.val.cells.toFinset.card
  let E := ∑ i : Fin S.val.leafNodes.length, w (S.val.leafNodes.get i)
  let count := PlaneNVBRawForestMeshV2.usedFixedPatchSteps (a := a) terminal
  have mass_subadditive : ∀ z : PlaneNVBNode r,
      A (z.child false) + A (z.child true) ≤ A z :=
    S.val.pricedComparisonMass_children_le_internal w subadditive
  have initial_count : count floor.val = 0 := by
    simpa only [start] using
      PlaneNVBRawForestMeshV2.usedFixedPatchSteps_zero comparator terminal leaf splitComparator
  have initial_mass : (∑ i : Fin floor.val.leafNodes.length,
      A (floor.val.leafNodes.get i)) = E :=
    PlaneNVBRawForestMeshV2.pricedComparisonMass_floor_sum_internal
      floor w length comparator start steps
  let Q (m : PlaneNVBCappedSearchMemory a) : Prop :=
    (∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt ((comparator 0).val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (m.mesh.val.refinement z.root) z.path) ∧
    m.creditPotential A β + β * (m.cost : NNReal) ≤
      E + β * ((W₀ + count m.mesh.val : ℕ) : NNReal)
  have initial : Q ⟨floor, fun _ => 0, W₀⟩ := by
    constructor
    · intro z internal
      simpa only [start] using internal
    · let m : PlaneNVBCappedSearchMemory a := ⟨floor, fun _ => 0, W₀⟩
      have potential : m.creditPotential A β = E :=
        (m.creditPotential_of_penalty_zero A β (fun _ => rfl)).trans initial_mass
      change m.creditPotential A β + β * (W₀ : NNReal) ≤
        E + β * ((W₀ + count floor.val : ℕ) : NNReal)
      rw [potential, initial_count, Nat.add_zero]
  have execute : ∀ (B : {b : ℕ // 0 < b}) (m u : PlaneNVBCappedSearchMemory a)
      (mark z : m.LiveLeaf),
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked m mark⟩
        (.execute mark.val z.val) ⟨B, .running u⟩ →
      Q m → 0 < w mark.val → β < m.priority w mark → Q u := by
    intro B m u mark z event previous positive active
    obtain ⟨inclusion, bound⟩ := previous
    generalize haction : PlaneNVBCappedSearchAction.execute mark.val z.val = action at event
    cases event with
    | execute B m u mark z fits descent matched split penalties cost =>
      constructor
      · intro node internal
        rw [split]
        exact m.mesh.val.isInternalAt_splitSelected_of_isInternalAt
          (m.mesh.val.refinementEdgeStar z.val) node (inclusion node internal)
      · have nondebit := m.creditPotential_execute_le u w A β mark z
          mass_subadditive split penalties
        have monotone : count m.mesh.val ≤ count u.mesh.val := by
          rw [split]
          exact PlaneNVBRawForestMeshV2.usedFixedPatchSteps_split_mono terminal m.mesh.val z.val
        by_cases good : ∀ node ∈ m.mesh.val.refinementEdgeStar z.val,
          PlaneNVBTree.isInternalAt (S.val.refinement node.root) node.path
        · have increase : count m.mesh.val + 1 ≤ count u.mesh.val := by
            rw [split]
            exact PlaneNVBRawForestMeshV2.usedFixedPatchSteps_add_one_le_of_good_patch
              comparator terminal leaf fixed splitComparator m.mesh.val z.val z.property
              (m.terminal_uniform_star z matched) inclusion good
          calc
            u.creditPotential A β + β * (u.cost : NNReal) =
                (u.creditPotential A β + β * (m.cost : NNReal)) + β := by
                  rw [cost, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
            _ ≤ (m.creditPotential A β + β * (m.cost : NNReal)) + β :=
              add_le_add (add_le_add nondebit le_rfl) le_rfl
            _ ≤ (E + β * ((W₀ + count m.mesh.val : ℕ) : NNReal)) + β :=
              add_le_add bound le_rfl
            _ = E + β * ((W₀ + (count m.mesh.val + 1) : ℕ) : NNReal) := by
              simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
            _ ≤ E + β * ((W₀ + count u.mesh.val : ℕ) : NNReal) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (show ((W₀ + (count m.mesh.val + 1) : ℕ) : NNReal) ≤
                  ((W₀ + count u.mesh.val : ℕ) : NNReal) from
                    Nat.cast_le.mpr (Nat.add_le_add_left increase W₀)) zero_le)
        · have outside : ¬ PlaneNVBTree.isInternalAt
              (S.val.refinement mark.val.root) mark.val.path := by
            intro internal
            exact good (m.terminal_patch_internal_of_mark_internal S mark z descent internal)
          have mass_eq : A mark.val = w mark.val :=
            S.val.pricedComparisonMass_outside_internal w mark.val outside
          have active_scalar : β < (m.penalty mark + (w mark.val)⁻¹)⁻¹ := by
            simpa only [PlaneNVBCappedSearchMemory.priority, ite_eq_left positive] using active
          have debit := m.creditPotential_execute_add_le u w A β mark z
            mass_subadditive split penalties positive active_scalar mass_eq
          calc
            u.creditPotential A β + β * (u.cost : NNReal) =
                (u.creditPotential A β + β) + β * (m.cost : NNReal) := by
                  rw [cost, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
                  ac_rfl
            _ ≤ m.creditPotential A β + β * (m.cost : NNReal) :=
              add_le_add debit le_rfl
            _ ≤ E + β * ((W₀ + count m.mesh.val : ℕ) : NNReal) := bound
            _ ≤ E + β * ((W₀ + count u.mesh.val : ℕ) : NNReal) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (show ((W₀ + count m.mesh.val : ℕ) : NNReal) ≤
                  ((W₀ + count u.mesh.val : ℕ) : NNReal) from
                    Nat.cast_le.mpr (Nat.add_le_add_left monotone W₀)) zero_le)
  have invariant := PlaneNVBCappedSearchEvent.memory_invariant_of_history Q β initial execute
    initialBudget last s history memory le_rfl
  have count_bound : count s.mesh.val ≤ length :=
    PlaneNVBRawForestMeshV2.usedFixedPatchSteps_le terminal s.mesh.val
  calc
    β * (s.cost : NNReal) ≤ s.creditPotential A β + β * (s.cost : NNReal) := le_add_self
    _ ≤ E + β * ((W₀ + count s.mesh.val : ℕ) : NNReal) := invariant.2
    _ ≤ E + β * ((W₀ + length : ℕ) : NNReal) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (show ((W₀ + count s.mesh.val : ℕ) : NNReal) ≤
          ((W₀ + length : ℕ) : NNReal) from
            Nat.cast_le.mpr (Nat.add_le_add_left count_bound W₀)) zero_le)

/-- Provider packaging for the exact assembly. Default proof arguments
are discharged from the theorem's existing local hypotheses. -/
theorem planeNVBCappedSearchFinitePrice
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z := by assumption)
    {initialBudget : {b : ℕ // 0 < b}}
    {last : PlaneNVBCappedSearchState a} {s : PlaneNVBCappedSearchMemory a}
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last := by assumption)
    (memory : last.stage = .running s ∨
      (∃ mark : s.LiveLeaf, last.stage = .marked s mark) ∨
      (∃ mark : s.LiveLeaf, last.stage = .capped s mark) ∨
      last.stage = .retained s := by assumption)
    {length : ℕ} {comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a}
    (start : comparator 0 = floor := by assumption)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ) := by assumption) :
    last.price target * (s.cost : NNReal) ≤
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) :=
  finite_price_comparison_core floor w target subadditive initialBudget last s
    history memory length comparator start steps

end SpaceTimeOptimality.Optimality.Provider
