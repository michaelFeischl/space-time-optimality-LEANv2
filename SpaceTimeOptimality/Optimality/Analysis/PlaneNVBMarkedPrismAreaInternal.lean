module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNestedPrismParentsInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBStrictMarkedHistoriesInternal

/-! Strict decreases on actual nested prism patches in both physical
area weights appearing in the planar residual estimator. -/

public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "TimeMesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

theorem PlaneNVBMeshV2.area_le_half_of_contains_split_internal (D F : Mesh) (refines : Ref D F)
    (b : Fin D.val.leafNodes.length) (q : Fin F.val.leafNodes.length)
    (sub : (a.nodeTriangle (F.val.leafNodes.get q)).triangle.closedInterior⊆(a.nodeTriangle (D.val.leafNodes.get b)).triangle.closedInterior)
    (split : PlaneNVBTree.isInternalAt (F.val.refinement (D.val.leafNodes.get b).root) (D.val.leafNodes.get b).path) :
    volume.real (a.nodeTriangle (F.val.leafNodes.get q)).triangle.closedInterior≤volume.real (a.nodeTriangle (D.val.leafNodes.get b)).triangle.closedInterior/2 := by
  obtain ⟨z,hz,_,_,hs,area⟩ := D.refined_leaf_area_internal F refines _ (List.get_mem _ q)
  obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hz
  have eq := D.cell_containers_eq_internal _ (F.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ q)).1 c b hs sub
  subst c
  exact area split

namespace PlaneNVBSpaceTimeMeshV2

/-- Both endpoint reduced meshes compare through their inherited time
parents, including the first and final time slabs. -/
theorem reduced_refinement_of_time_parent_internal (P Q : TimeMesh) {k : {d : ℕ // 2≤d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (i j)
    (time : Q.time.slab j⊆P.time.slab i) :
    Ref (planeNVBReducedSpatialInternal P.time P.spatial i) (planeNVBReducedSpatialInternal Q.time Q.spatial j) := by
  have parent (s : Fin Q.time.slabCount) (b) (hs : Q.time.slab s⊆P.time.slab b) : Ref (P.spatial b) (Q.spatial s) := by
    obtain ⟨c,hc,ref⟩ := (reachable_parent_internal reach).2 s
    have e : c=b := by
      by_contra ne
      obtain ⟨t,ht⟩ := Q.time.slab_nonempty s
      exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨hc ht,hs ht⟩
    rwa [e] at ref
  have left := (P.reduced_refines_adjacent_internal i i (.inl rfl)).trans (parent j i time)
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  have cur := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp left z hz
  unfold planeNVBReducedSpatialInternal
  split_ifs with hs
  · let s : Fin Q.time.slabCount := ⟨j.val+1,hs⟩
    obtain ⟨b,hb,ref⟩ := (reachable_parent_internal reach).2 s
    have side := TimePartition.parents_equal_or_successive P.time Q.time
      (show Q.time.successor j=some s by simp [TimePartition.successor,hs,s]) time hb
    have right := (P.reduced_refines_adjacent_internal i b side).trans ref
    exact ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
      ⟨cur,(PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp right z hz⟩
  · exact cur

/-- On each actual descendant of a marked old prism, both its active
triangle and the triangle containing it on its reduced outgoing mesh
have at most half of the corresponding old areas. -/
theorem markedPrism_areas_le_half_internal (P Q : TimeMesh) (k : {d : ℕ // 2≤d}) (S : Finset P.BulkTagInternal)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (realizes : ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧
      ∀ z∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path)
    (b : P.PrismTagInternal) (q : Q.PrismTagInternal) (mark : Sum.inr b∈S) (parent : P.IsPrismParentInternal Q b q) :
    let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
    let F := planeNVBReducedSpatialInternal Q.time Q.spatial q.1
    let bo := planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2
    let qo := planeNVBReducedCellIndexInternal Q.time Q.spatial q.1 q.2
    volume.real (Q.prismCellInternal q)≤volume.real (P.prismCellInternal b)/2 ∧
      volume.real (a.nodeTriangle (F.val.leafNodes.get qo)).triangle.closedInterior≤
        volume.real (a.nodeTriangle (D.val.leafNodes.get bo)).triangle.closedInterior/2 := by
  intro D F bo qo
  have split := P.strict_marked_histories_internal Q k S reach realizes b mark q.1 parent.1
  obtain ⟨i,hi,ref⟩ := (reachable_parent_internal reach).2 q.1
  have ei : i=b.1 := by
    by_contra ne
    obtain ⟨t,ht⟩ := Q.time.slab_nonempty q.1
    exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨hi ht,parent.1 ht⟩
  rw [ei] at ref
  refine ⟨(P.spatial b.1).area_le_half_of_contains_split_internal (Q.spatial q.1) ref b.2 q.2 parent.2 split.1,?_⟩
  have red := P.reduced_refinement_of_time_parent_internal Q reach b.1 q.1 parent.1
  obtain ⟨z,hz,_,_,sub,area⟩ := D.refined_leaf_area_internal F red _ (List.get_mem _ qo)
  obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hz
  have inside := planeNVBReducedCell_contains_internal Q.time Q.spatial q.1 q.2
  have old := planeNVBReducedCell_contains_internal P.time P.spatial b.1 b.2
  have nonempty := ((Q.spatial q.1).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ q.2)).1
  have same : c=bo := D.cell_containers_eq_internal _ nonempty c bo (inside.trans sub) (parent.2.trans old)
  rw [same] at area
  exact area split.2

end PlaneNVBSpaceTimeMeshV2
end SpaceTimeOptimality.Optimality
