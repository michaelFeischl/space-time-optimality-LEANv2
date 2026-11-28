module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFiniteSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionAncestorStepInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionNeighborClosureInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestPathInjectiveInternal

/-! The finite search's internal-cell cutoff preserves spatial subadditivity
on every cell of the common interval forest, including arbitrary competitors. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}

theorem OneDimForestMesh.child_internal_implies_parent_internal (A B : OneDimForestMesh domain roots)
    (s : SpatialInterval) (hs : s∈A.cells) (side : Bool) (hc : s.midpointChild side∈B.internalCells) :
    s∈B.internalCells := by
  obtain ⟨i,_,hp⟩ := List.mem_flatMap.mp hs
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,q,hq,he⟩ := (B.mem_internalCells_iff _).mp hc
  rw [← domain.oneDimForestCell_append_singleton] at he
  obtain ⟨rfl,rfl⟩ := domain.oneDimForestCell_root_path_injective roots he
  exact (B.mem_internalCells_iff _).mpr ⟨i,p,OneDimTreeRefines.internalPaths_parent _ _ _ hq,rfl⟩

/-- Subadditivity on each physical fine slab transfers to exactly the finite
sum used by the actual local priced search. -/
theorem oneDimFiniteSearchWeight_children_le_internal
    (F : OneDimSpaceTimeMesh domain roots T) (I : ℝ × ℝ) (e : Fin F.time.slabCount → SpatialInterval → NNReal)
    (A : OneDimForestMesh domain roots) (s : SpatialInterval) (hs : s∈A.cells)
    (he : ∀ j, e j (s.midpointChild false)+e j (s.midpointChild true)≤e j s) :
    let w := oneDimFiniteSearchWeightInternal F I e
    w (s.midpointChild false)+w (s.midpointChild true)≤w s := by
  classical
  let U := oneDimFiniteSearchWeightSupportInternal F I s
  have sub b : oneDimFiniteSearchWeightSupportInternal F I (s.midpointChild b) ⊆ U := by
    intro j hj
    obtain ⟨hI,hc⟩ := (mem_oneDimFiniteSearchWeightSupportInternal ..).mp hj
    exact (mem_oneDimFiniteSearchWeightSupportInternal ..).mpr
      ⟨hI,A.child_internal_implies_parent_internal (F.spatial j) s hs b hc⟩
  change (∑ j ∈ _, e j (s.midpointChild false))+(∑ j∈_,e j (s.midpointChild true))≤∑ j∈U,e j s
  calc
    _ ≤ (∑ j∈U,e j (s.midpointChild false))+(∑ j∈U,e j (s.midpointChild true)) :=
      add_le_add (Finset.sum_le_sum_of_subset (sub false)) (Finset.sum_le_sum_of_subset (sub true))
    _ ≤ _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => he j

end SpaceTimeOptimality.Optimality
