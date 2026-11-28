module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalInternalNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The finite Binev search weight over the actual leaves of a fine
one-dimensional space-time mesh. The local physical error `e_J(T)` is a
parameter here and must later be supplied by the volume/data projectors. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Fine time leaves contained in a candidate time node for which the
specified physical interval was genuinely bisected in the fine slab mesh. -/
@[expose] noncomputable def oneDimFiniteSearchWeightSupportInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ) (T : SpatialInterval) : Finset (Fin F.time.slabCount) := by
  classical
  exact Finset.univ.filter fun j =>
    F.time.slab j ⊆ Ioc I.1 I.2 ∧ T ∈ (F.spatial j).internalCells

/-- The source's finite local search weight `ê_I(T)` for an arbitrary
nonnegative local error formula `e_J(T)`, indexed by the actual fine slab.
Only genuinely internal fine spatial nodes contribute. -/
@[expose] noncomputable def oneDimFiniteSearchWeightInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ)
    (e : Fin F.time.slabCount → SpatialInterval → NNReal)
    (T : SpatialInterval) : NNReal :=
  ∑ j ∈ oneDimFiniteSearchWeightSupportInternal F I T, e j T

/-- A fine slab occurs in the search weight exactly when its actual
half-open time interval lies in the candidate and T is a bisected parent. -/
theorem mem_oneDimFiniteSearchWeightSupportInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ) (T : SpatialInterval) (j : Fin F.time.slabCount) :
    j ∈ oneDimFiniteSearchWeightSupportInternal F I T ↔
      F.time.slab j ⊆ Ioc I.1 I.2 ∧ T ∈ (F.spatial j).internalCells := by
  classical
  simp [oneDimFiniteSearchWeightSupportInternal]

/-- Every term actually charged by the fine-mesh sum lies in the physical
domain, so the local error's off-domain totalization is never selected. -/
theorem oneDimFiniteSearchWeightSupport_cell_subset_domain
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ) (T : SpatialInterval) (j : Fin F.time.slabCount)
    (hj : j ∈ oneDimFiniteSearchWeightSupportInternal F I T) :
    T.oneDimClosedCell ⊆ domain.oneDimClosedCell :=
  (F.spatial j).internalCell_subset_domain T
    ((mem_oneDimFiniteSearchWeightSupportInternal F I T j).mp hj).2

/-- If T was not bisected on any contained fine time leaf, its finite
search weight is zero, including the empty-sum case. -/
theorem oneDimFiniteSearchWeight_eq_zero_of_not_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ)
    (e : Fin F.time.slabCount → SpatialInterval → NNReal)
    (T : SpatialInterval)
    (h : ∀ j : Fin F.time.slabCount,
      F.time.slab j ⊆ Ioc I.1 I.2 → T ∉ (F.spatial j).internalCells) :
    oneDimFiniteSearchWeightInternal F I e T = 0 := by
  classical
  unfold oneDimFiniteSearchWeightInternal
  apply Finset.sum_eq_zero
  intro j hj
  have hp := (mem_oneDimFiniteSearchWeightSupportInternal F I T j).mp hj
  exact False.elim ((h j hp.1) hp.2)

/-- The search's leaf sum `Ê_I(M)` over the actual physical leaves of the
retained mesh, with no contribution from duplicate list presentations. -/
@[expose] noncomputable def oneDimFiniteSearchLeafSumInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (I : ℝ × ℝ)
    (e : Fin F.time.slabCount → SpatialInterval → NNReal)
    (M : OneDimForestMesh domain rootCount) : NNReal := by
  classical
  exact ∑ T ∈ M.cells.toFinset, oneDimFiniteSearchWeightInternal F I e T

end SpaceTimeOptimality.Optimality
