module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNestedRealizationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRefinedLeafStatusInternal

/-! Marked active and outgoing reduced triangle histories really split on
the nested planar realization, also when the new endpoint is inside an old
time interval or is the terminal endpoint. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem parent_eq {P Q : TimePartition T} {q : Fin Q.slabCount} {i j : Fin P.slabCount}
    (hi : Q.slab q⊆P.slab i) (hj : Q.slab q⊆P.slab j) : i=j := by
  by_contra ne
  obtain ⟨t,ht⟩ := Q.slab_nonempty q
  exact (P.slabs_disjoint _ _ ne).le_bot ⟨hi ht,hj ht⟩

/-- For each marked old prism both spatial histories required by the
companion's reduction estimate are internal on every contained time slab. -/
theorem strict_marked_histories_internal (P Q : Mesh) (k : {d : ℕ // 2≤d}) (S : Finset P.BulkTagInternal)
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (realizes : ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧
      ∀ z∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path)
    (b : P.PrismTagInternal) (hb : Sum.inr b∈S) (q : Fin Q.time.slabCount) (sub : Q.time.slab q⊆P.time.slab b.1) :
    let z := (P.spatial b.1).val.leafNodes.get b.2
    let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
    let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
    PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path ∧
      PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal Q.time Q.spatial q).val.refinement old.root) old.path := by
  intro z D old
  have fulfill (t : Fin Q.time.slabCount) (i) (hs : Q.time.slab t⊆P.time.slab i) :
      ∀ y∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((Q.spatial t).val.refinement y.root) y.path := by
    obtain ⟨i',hs',split⟩ := realizes t
    rwa [parent_eq hs' hs] at split
  have adjacent (t : Fin Q.time.slabCount) (i) (hs : Q.time.slab t⊆P.time.slab i)
      (side : b.1=i ∨ P.time.successor b.1=some i) :
      PlaneNVBTree.isInternalAt ((Q.spatial t).val.refinement old.root) old.path := by
    have ref := P.reduced_refines_adjacent_internal b.1 i side
    rcases D.leaf_or_split_of_refinement_internal _ ref old (List.get_mem _ _) with leaf|split
    · exact fulfill t i hs old (P.markedSpatialRequests_reduced_internal S b hb i side leaf)
    · obtain ⟨i',hs',hpatch⟩ := (reachable_parent_internal reach).2 t
      rw [parent_eq hs' hs] at hpatch
      exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp hpatch old split
  refine ⟨fulfill q b.1 sub z (P.markedSpatialRequests_own_internal S b hb),?_⟩
  have cur := adjacent q b.1 sub (.inl rfl)
  unfold planeNVBReducedSpatialInternal
  split_ifs with hs
  · let t : Fin Q.time.slabCount := ⟨q.val+1,hs⟩
    obtain ⟨i,hi,_⟩ := (reachable_parent_internal reach).2 t
    have next : Q.time.successor q=some t := by simp [TimePartition.successor,hs,t]
    have side := TimePartition.parents_equal_or_successive P.time Q.time next sub hi
    exact ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl old).mpr ⟨cur,adjacent t i hi side⟩
  · exact cur

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
