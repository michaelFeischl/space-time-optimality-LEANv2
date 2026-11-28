module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchRetainedPrice

public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchEvent

/-- Every initialized retained prefix satisfies the planar stopping-price comparison
against every independent unpriced comparator history from its floor. -/
theorem retained_price_comparison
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
          ((floor.val.cells.toFinset.card + length : ℕ) : NNReal)) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchRetainedPrice

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality

