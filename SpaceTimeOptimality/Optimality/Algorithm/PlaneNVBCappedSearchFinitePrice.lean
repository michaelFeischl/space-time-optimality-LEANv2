module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchFinitePrice

public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchEvent

/-- Every finite initialized search prefix pays no more than the leaf error
plus final-price patch cost of any unpriced comparator history from its floor. -/
theorem finite_price_comparison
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
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchFinitePrice

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality

