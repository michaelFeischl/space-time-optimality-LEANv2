module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedSpatialRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedFloorClosureInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTimeRefinementLiftInternal
public import SpaceTimeOptimality.Optimality.Temporal.ExactMarkedSectionPartitionInternal

/-! Exact operational output of the interval nested refinement for given
marks, with invariance under the order of subdivisions. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd) (k : {d : ℕ // 2 ≤ d})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Mt : Finset (Fin Q.time.slabCount)) (Mx : Finset Q.PrismTag)

/-- Apply precisely the prescribed marks and their temporal closure; copy
the post-bisection spatial mesh from the unique original parent on each
child and overlay the source's two uniform floors. -/
@[expose] def IsNestedMarkedOutputInternal (U : OneDimSpaceTimeMesh domain roots tEnd) : Prop :=
  let S := Q.time.closedTimeMarksInternal k Cgrad Mt
  let A := Q.markedSpatialMeshInternal Mx
  ∃ (T : TimePartition tEnd) (s : Fin T.slabCount → OneDimForestMesh domain roots),
    Q.time.IsMarkedSectionPartitionInternal k S T ∧
    (∀ v, ∃ i, T.slab v ⊆ Q.time.slab i ∧ s v = A.spatial i) ∧
    U = (OneDimSpaceTimeMesh.mk T s).closeNestedFloorsInternal CrCFL

private theorem nested_marked_output_unique {V W : OneDimSpaceTimeMesh domain roots tEnd}
    (hV : Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx V)
    (hW : Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx W) : V = W := by
  obtain ⟨T,s,ht,hs,rfl⟩ := hV
  obtain ⟨R,f,hr,hf,rfl⟩ := hW
  have he := Q.time.existsUnique_markedSectionPartition_internal k (Q.time.closedTimeMarksInternal k Cgrad Mt)
  have hTR := he.unique ht hr
  subst R
  have hsf : s = f := by
    funext v
    obtain ⟨i,hi,hsi⟩ := hs v
    obtain ⟨j,hj,hfj⟩ := hf v
    have hij : i = j := by
      by_contra hne
      obtain ⟨x,hx⟩ := T.slab_nonempty v
      exact (Q.time.slabs_disjoint i j hne).le_bot ⟨hi hx,hj hx⟩
    exact hsi.trans (hij ▸ hfj.symm)
  rw [hsf]

/-- For fixed marks there is a unique geometric output, independent of
the order of processing simultaneous requests. -/
theorem existsUnique_nestedMarkedOutput_internal :
    ∃! U, Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U := by
  let S := Q.time.closedTimeMarksInternal k Cgrad Mt
  let A := Q.markedSpatialMeshInternal Mx
  obtain ⟨T,ht,hchild,hrest⟩ := Q.time.exists_markedEqualSections_internal k S
  obtain ⟨s,_,hs⟩ := A.exists_timeRefinement_inheritingSpatial_internal T k ht
  let U := (OneDimSpaceTimeMesh.mk T s).closeNestedFloorsInternal CrCFL
  have hau : Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U :=
    ⟨T,s,⟨hchild,hrest⟩,hs,rfl⟩
  exact ⟨U,hau, fun _ hw => nested_marked_output_unique Q k Cgrad CrCFL Mt Mx hw hau⟩

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
