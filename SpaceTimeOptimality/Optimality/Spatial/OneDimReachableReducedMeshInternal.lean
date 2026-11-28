module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal

/-! Monotonicity of the physical endpoint common coarsening along an
arbitrary space-time refinement, including across old time interfaces. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- Every original reduced mesh is coarser than the spatial mesh on its own slab. -/
theorem reducedSpatial_refines_current_internal (P : OneDimSpaceTimeMesh domain roots tEnd)
    (i : Fin P.time.slabCount) : (P.reducedSpatial i).Refines (P.spatial i) := by
  by_cases hi : i.val+1 < P.time.slabCount
  · rw [P.reducedSpatial_of_successor i hi]
    exact OneDimForestMesh.refines_treeMeet_left _ _
  · rw [P.reducedSpatial_of_final i hi]
    exact OneDimForestMesh.refines_refl _

/-- Refinement preserves both the physical spatial mesh and its common
coarsening with the next slab, on every descendant of a given time slab. -/
theorem reachable_refines_spatial_and_reduced_internal (k : {d : ℕ // 2 ≤ d})
    (h : P.Reachable k U) (q : Fin U.time.slabCount) (i : Fin P.time.slabCount)
    (hq : U.time.slab q ⊆ P.time.slab i) :
    (P.spatial i).Refines (U.spatial q) ∧
      (P.reducedSpatial i).Refines (U.reducedSpatial q) := by
  have hparent := (reachable_initial_slab_refinement k P U h).2
  have hfine {v : Fin U.time.slabCount} {j : Fin P.time.slabCount}
      (hv : U.time.slab v ⊆ P.time.slab j) : (P.spatial j).Refines (U.spatial v) := by
    obtain ⟨a,ha,href⟩ := hparent v
    have he : a = j := by
      by_contra hne
      obtain ⟨x,hx⟩ := U.time.slab_nonempty v
      exact (P.time.slabs_disjoint a j hne).le_bot ⟨ha hx,hv hx⟩
    rwa [← he]
  have hcurrent := OneDimForestMesh.refines_trans (P.reducedSpatial_refines_current_internal i) (hfine hq)
  refine ⟨hfine hq, ?_⟩
  by_cases hi : q.val+1 < U.time.slabCount
  · rw [U.reducedSpatial_of_successor q hi]
    apply OneDimForestMesh.refines_treeMeet_greatest hcurrent
    let r : Fin U.time.slabCount := ⟨q.val+1,hi⟩
    obtain ⟨j,hj,hr⟩ := hparent r
    have hs : U.time.successor q = some r := by simp [TimePartition.successor,hi,r]
    rcases P.time.parents_equal_or_successive U.time hs hq hj with he|hnext
    · exact OneDimForestMesh.refines_trans (he ▸ P.reducedSpatial_refines_current_internal i) hr
    · unfold TimePartition.successor at hnext
      split at hnext
      next hn =>
        cases hnext
        rw [P.reducedSpatial_of_successor i hn]
        exact OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeMeet_right _ _) hr
      next => contradiction
  · rwa [U.reducedSpatial_of_final q hi]

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
