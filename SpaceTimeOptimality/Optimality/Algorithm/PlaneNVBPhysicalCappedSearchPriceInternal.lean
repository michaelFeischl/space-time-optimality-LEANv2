module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetentionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTruncatedSubadditiveInternal

/-! Actual fine-solution and original-load weights in the capped planar search. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (i : Fin K.slabCount)

/-- The actual truncated physical leaf sum pays for every initialized finite
prefix. Binary subadditivity is supplied by the physical projector proof. -/
theorem planeNVBPhysicalCappedSearch_finite_price_internal
    (floor : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (target : {t : NNReal // 0 < t}) (initialBudget : {b : ℕ // 0 < b})
    (last : PlaneNVBCappedSearchState a) (memory : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor
          (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K i)
          target before action after)
      ⟨initialBudget, .ready⟩ last)
    (stage : last.stage = .running memory ∨
      (∃ mark : memory.LiveLeaf, last.stage = .marked memory mark) ∨
      (∃ mark : memory.LiveLeaf, last.stage = .capped memory mark) ∨
      last.stage = .retained memory)
    (length : ℕ)
    (comparator : Fin (length + 1) → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (start : comparator 0 = floor)
    (steps : ∀ n : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator n.castSucc) (comparator n.succ)) :
    last.price target * (memory.cost : NNReal) ≤
      planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K i
        (comparator (Fin.last length)) +
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) := by
  exact PlaneNVBCappedSearchEvent.finite_price_comparison floor
    (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K i) target
    (fun node => planeNVBSearchCellTruncatedPrice_children_le_internal I M j p x hx f K i node)
    initialBudget last memory history stage length comparator start steps

/-- Every actual terminal search on the true physical truncated weights is
retained whenever the physical comparator sum is strictly affordable. -/
theorem planeNVBPhysicalCappedSearch_retained_of_affordable_internal
    (floor : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (target : {t : NNReal // 0 < t}) (initialBudget : {b : ℕ // 0 < b})
    (last : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor
          (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K i)
          target before action after)
      ⟨initialBudget, .ready⟩ last)
    (length : ℕ)
    (comparator : Fin (length + 1) → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (start : comparator 0 = floor)
    (steps : ∀ n : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator n.castSucc) (comparator n.succ))
    (affordable :
      planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K i
        (comparator (Fin.last length)) +
      last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
        last.price target * (last.budget.val : NNReal))
    (terminal : ¬ ∃ (action : PlaneNVBCappedSearchAction r)
      (next : PlaneNVBCappedSearchState a),
      last.budget = next.budget ∧
        PlaneNVBCappedSearchEvent floor
          (planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K i)
          target last action next) :
    ∃ memory : PlaneNVBCappedSearchMemory a, last.stage = .retained memory := by
  exact PlaneNVBCappedSearchEvent.retained_of_terminal_of_strict_comparator_affordability
    (fun node => planeNVBSearchCellTruncatedPrice_children_le_internal I M j p x hx f K i node)
    initialBudget last history length comparator start steps affordable terminal

end SpaceTimeOptimality.Optimality
