module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedMidpointCellsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSlabwiseRefinementReachableInternal
public import SpaceTimeOptimality.Optimality.Analysis.BulkMarkingInternal

/-! The spatial bisection requests in the nested one-dimensional algorithm,
including the old reduced leaf on both sides of the outgoing interface. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd)

/-- The physical leaf specified by the mesh's finite prism tag. -/
@[expose] noncomputable def cellAtPrismTagInternal (q : Q.PrismTag) :
    {c : SpatialInterval // c ∈ (Q.spatial q.1).cells} :=
  ⟨(Q.spatial q.1).cells.get q.2, List.get_mem _ _⟩

/-- Each marked prism requests its own leaf and also its old reduced leaf on
the current slab and on its immediate successor whenever present. -/
@[expose] def nestedSpatialRequestsInternal (M : Finset Q.PrismTag) (i : Fin Q.time.slabCount) :
    Set SpatialInterval :=
  {T | ∃ q ∈ M, (q.1 = i ∧ T = (Q.cellAtPrismTagInternal q).val) ∨
    ((q.1 = i ∨ Q.time.successor q.1 = some i) ∧
      T = (Q.reducedCellInternal q.1 (Q.cellAtPrismTagInternal q)).val)}

/-- Spatial stage of nested refinement before carrying the meshes to the
time children and enforcing the physical CFL floors. -/
@[expose] noncomputable def markedSpatialMeshInternal (M : Finset Q.PrismTag) : OneDimSpaceTimeMesh domain roots tEnd :=
  ⟨Q.time, fun i => (Q.spatial i).splitMarkedCellsInternal (Q.nestedSpatialRequestsInternal M i)⟩

theorem markedSpatialMeshInternal_reachable (k : {d : ℕ // 2 ≤ d}) (M : Finset Q.PrismTag) :
    Q.Reachable k (Q.markedSpatialMeshInternal M) := by
  apply reachable_of_slabwise_refines
  intro i
  exact (Q.spatial i).refines_splitMarkedCellsInternal _

/-- On every marked prism the spatial stage refines the mesh obtained by
bisecting the named fine leaf. Its reduced endpoint mesh simultaneously
refines the elementary bisection of the old reduced leaf. -/
theorem markedSpatialMeshInternal_refines_both_bisections
    (M : Finset Q.PrismTag) (q : Q.PrismTag) (hm : q ∈ M) :
    let T := Q.cellAtPrismTagInternal q
    let C := Q.reducedCellInternal q.1 T
    let U := Q.markedSpatialMeshInternal M
    ((Q.spatial q.1).splitMarkedCellsInternal {T.val}).Refines (U.spatial q.1) ∧
      ((Q.reducedSpatial q.1).splitMarkedCellsInternal {C.val}).Refines (U.reducedSpatial q.1) := by
  intro T C U
  have hcurrent : {T.val} ⊆ Q.nestedSpatialRequestsInternal M q.1 := by
    rintro t ⟨⟩
    exact ⟨q,hm,Or.inl ⟨rfl,rfl⟩⟩
  have hred (i : Fin Q.time.slabCount) (hi : q.1 = i ∨ Q.time.successor q.1 = some i) :
      {C.val} ⊆ Q.nestedSpatialRequestsInternal M i := by
    rintro t ⟨⟩
    exact ⟨q,hm,Or.inr ⟨hi,rfl⟩⟩
  refine ⟨OneDimForestMesh.splitMarkedCellsInternal_mono (OneDimForestMesh.refines_refl _) hcurrent, ?_⟩
  by_cases hs : q.1.val+1 < Q.time.slabCount
  · let j : Fin Q.time.slabCount := ⟨q.1.val+1,hs⟩
    have hj : Q.time.successor q.1 = some j := by simp [TimePartition.successor,hs,j]
    rw [U.reducedSpatial_of_successor q.1 hs]
    apply OneDimForestMesh.refines_treeMeet_greatest
    · apply OneDimForestMesh.splitMarkedCellsInternal_mono _ (hred _ (Or.inl rfl))
      rw [Q.reducedSpatial_of_successor q.1 hs]
      exact OneDimForestMesh.refines_treeMeet_left _ _
    · apply OneDimForestMesh.splitMarkedCellsInternal_mono _ (hred j (Or.inr hj))
      rw [Q.reducedSpatial_of_successor q.1 hs]
      exact OneDimForestMesh.refines_treeMeet_right _ _
  · rw [U.reducedSpatial_of_final q.1 hs]
    apply OneDimForestMesh.splitMarkedCellsInternal_mono _ (hred _ (Or.inl rfl))
    rw [Q.reducedSpatial_of_final q.1 hs]
    exact OneDimForestMesh.refines_refl _

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
