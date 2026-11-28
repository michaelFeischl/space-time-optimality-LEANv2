module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabwiseRefinementReachableInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMeshCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationPhysicalMax
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeAdmissibilityInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties

/-! Reverse-CFL closure on an actual proposed interval time grid.
Each slab receives only its own floor and the predecessor's floor if present. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd) (CrCFL : {c : ℝ // 0 < c})

/-- First uniform generation of the common base forest with squared diameter
at most CrCFL times the actual proposed slab duration. -/
noncomputable def nestedSlabFloorInternal (i : Fin Q.time.slabCount) :=
  OneDimUniformFloor.mesh domain roots 0 ⟨1,le_rfl⟩ CrCFL ⟨Q.time.slabLength i,Q.time.slabLength_pos i⟩

/-- Overlay the proposed current mesh with the floor for this duration and
also the preceding duration, when the slab has a predecessor. -/
@[expose] noncomputable def closeNestedFloorsInternal : OneDimSpaceTimeMesh domain roots tEnd :=
  ⟨Q.time, fun i =>
    let current := (Q.spatial i).treeJoin (Q.nestedSlabFloorInternal CrCFL i)
    if h : 0 < i.val then
      current.treeJoin (Q.nestedSlabFloorInternal CrCFL ⟨i.val-1,by omega⟩)
    else current⟩

theorem closeNestedFloorsInternal_pointwise (i : Fin Q.time.slabCount) :
    (Q.spatial i).Refines ((Q.closeNestedFloorsInternal CrCFL).spatial i) ∧
      (Q.nestedSlabFloorInternal CrCFL i).Refines ((Q.closeNestedFloorsInternal CrCFL).spatial i) := by
  let U := (Q.spatial i).treeJoin (Q.nestedSlabFloorInternal CrCFL i)
  have hU : U.Refines ((Q.closeNestedFloorsInternal CrCFL).spatial i) := by
    dsimp only [closeNestedFloorsInternal]
    split
    · exact OneDimForestMesh.refines_treeJoin_left _ _
    · exact OneDimForestMesh.refines_refl _
  exact ⟨OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_left _ _) hU,
    OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_right _ _) hU⟩

/-- Both sides of an outgoing interface contain the floor for its left
slab, so their largest common coarsening also contains this floor. -/
theorem nestedSlabFloorInternal_refines_reduced (i : Fin Q.time.slabCount) :
    (Q.nestedSlabFloorInternal CrCFL i).Refines ((Q.closeNestedFloorsInternal CrCFL).reducedSpatial i) := by
  let U := Q.closeNestedFloorsInternal CrCFL
  have hself := (Q.closeNestedFloorsInternal_pointwise CrCFL i).2
  by_cases hi : i.val + 1 < Q.time.slabCount
  · rw [U.reducedSpatial_of_successor i hi]
    apply OneDimForestMesh.refines_treeMeet_greatest hself
    let next : Fin Q.time.slabCount := ⟨i.val+1,hi⟩
    have hnext : 0 < next.val := Nat.succ_pos _
    change (Q.nestedSlabFloorInternal CrCFL i).Refines ((Q.closeNestedFloorsInternal CrCFL).spatial next)
    simp only [closeNestedFloorsInternal,dite_eq_left hnext, next, Nat.add_sub_cancel]
    exact OneDimForestMesh.refines_treeJoin_right _ _
  · rwa [U.reducedSpatial_of_final i hi]

/-- On a forward-graded proposed grid the prescribed neighbor floors give
an admissible reachable refinement of all proposed spatial meshes. -/
theorem closeNestedFloorsInternal_reachable_admissible (k : {d : ℕ // 2 ≤ d})
    (Cgrad : {c : ℝ // 1 ≤ c}) (hgrad : Q.time.IsForwardGraded Cgrad) :
    Q.Reachable k (Q.closeNestedFloorsInternal CrCFL) ∧
      (Q.closeNestedFloorsInternal CrCFL).IsAdmissible Cgrad CrCFL := by
  constructor
  · apply reachable_of_slabwise_refines
    exact fun i => (Q.closeNestedFloorsInternal_pointwise CrCFL i).1
  constructor
  · intro i hi
    change i.val + 1 < Q.time.slabCount at hi
    change Q.time.slabLength ⟨i.val+1,hi⟩ ≤ Cgrad.val * Q.time.slabLength i
    exact hgrad i ⟨i.val+1,hi⟩ (by simp [TimePartition.successor,hi])
  · intro i c hc
    let F := Q.nestedSlabFloorInternal CrCFL i
    obtain ⟨T,hT,hsub⟩ := Q.nestedSlabFloorInternal_refines_reduced CrCFL i c hc
    obtain ⟨q,hq,_,_,hmax,_⟩ := (OneDimUniformFloor.mesh_iff_firstPhysicalFloor domain roots
      0 ⟨1,le_rfl⟩ CrCFL ⟨Q.time.slabLength i,Q.time.slabLength_pos i⟩ F).mpr rfl
    change T ∈ F.cells at hT
    rw [hq] at hT hmax
    have hdiam := oneDimUniformGenerationMesh_cell_length domain roots (0+q) T hT
    dsimp only at hmax
    rw [oneDimUniformGenerationMesh_physicalMaxSq_eq,div_one] at hmax
    have hd := Metric.diam_mono hsub T.oneDimClosedCell_isCompact.isBounded
    apply (pow_le_pow_left₀ Metric.diam_nonneg hd 2).trans
    change Metric.diam T.oneDimClosedCell ^ 2 ≤ CrCFL.val * Q.time.slabLength i
    rwa [T.oneDimClosedCell_diam,hdiam]

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
