module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTimeRefinementLiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabwiseRefinementReachableInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementPropertiesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimAdmissibleComparisonMesh
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs

/-! Exact physical reachability and membership of the three-neighbor
candidate in the one-dimensional comparison class. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

theorem reachable_iff_time_and_spatial_refinement
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (k : {q : ℕ // 2 ≤ q})
    (P Q : OneDimSpaceTimeMesh domain rootCount tEnd) :
    P.Reachable k Q ↔ P.time.IsEqualMSectionRefinement k Q.time ∧
      ∀ i : Fin Q.time.slabCount, ∃ j : Fin P.time.slabCount,
        Q.time.slab i ⊆ P.time.slab j ∧ (P.spatial j).Refines (Q.spatial i) := by
  refine ⟨reachable_initial_slab_refinement k P Q, ?_⟩
  rintro ⟨htime,hspatial⟩
  obtain ⟨s,hchain,hancestor⟩ := P.exists_timeRefinement_inheritingSpatial_internal Q.time k htime
  apply hchain.trans (reachable_of_slabwise_refines k Q.time s Q.spatial ?_)
  intro i
  obtain ⟨j,hj,heq⟩ := hancestor i
  obtain ⟨l,hl,href⟩ := hspatial i
  have hjl : j = l := by
    by_contra hne
    obtain ⟨x,hx⟩ := Q.time.slab_nonempty i
    exact (P.time.slabs_disjoint j l hne).le_bot ⟨hj hx, hl hx⟩
  rwa [heq, hjl]

/-- A graded time refinement and stopping meshes refining the source's first
physical floors give an actual generated admissible three-neighbor candidate. -/
theorem exists_admissibleComparisonMesh_neighborOverlay
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (k : {q : ℕ // 2 ≤ q})
    (P M : OneDimSpaceTimeMesh domain rootCount tEnd)
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (htime : P.time.IsEqualMSectionRefinement k M.time) (hgraded : M.time.IsForwardGraded Cgrad)
    (hbase : ∀ j, (P.spatial j).Refines (oneDimUniformGenerationMesh domain rootCount gStar))
    (hfloors : ∀ i, (OneDimUniformFloor.mesh domain rootCount gStar Cgrad CrCFL
      ⟨M.time.slabLength i, M.time.slabLength_pos i⟩).Refines (M.spatial i)) :
    ∃ Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL P,
      Q.val = M.neighborOverlayInternal := by
  obtain ⟨s,hchain,hancestor⟩ := P.exists_timeRefinement_inheritingSpatial_internal M.time k htime
  have hreach : P.Reachable k M := by
    apply hchain.trans (reachable_of_slabwise_refines k M.time s M.spatial ?_)
    intro i
    obtain ⟨j,_,hj⟩ := hancestor i
    let len : {t : ℝ // 0 < t} := ⟨M.time.slabLength i, M.time.slabLength_pos i⟩
    let G := OneDimUniformFloor.mesh domain rootCount gStar Cgrad CrCFL len
    obtain ⟨_,_,_,href,_,_⟩ := (OneDimUniformFloor.mesh_iff_firstPhysicalFloor
      domain rootCount gStar Cgrad CrCFL len G).mpr rfl
    rw [hj]
    exact OneDimForestMesh.refines_trans (hbase j) (OneDimForestMesh.refines_trans href (hfloors i))
  exact ⟨⟨_,hreach.trans (M.reachable_neighborOverlay k),
    M.neighborOverlay_isAdmissible_of_uniformFloors gStar Cgrad CrCFL hgraded hfloors⟩,rfl⟩

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
