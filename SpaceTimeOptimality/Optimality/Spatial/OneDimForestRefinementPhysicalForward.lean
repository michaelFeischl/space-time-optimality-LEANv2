module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementStructural
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeLeafExtension
public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendantPrefix

public section

namespace SpaceTimeOptimality.Optimality

/-- Every fine physical leaf cell lies in a coarse physical leaf cell under structural refinement. -/
theorem OneDimForestMesh.structuralRefinement_cells_contained
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hMN : M.StructurallyRefines N) (c : SpatialInterval)
    (hc : c ∈ N.cells) :
    ∃ d ∈ M.cells, Set.Icc c.left c.right ⊆ Set.Icc d.left d.right := by
  obtain ⟨root, hroot, hcell⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcell
  obtain ⟨p, hp, suffix, hqeq⟩ :=
    (hMN root).fine_leaf_extends_coarse_leaf q hq
  refine ⟨domain.oneDimForestCell rootCount root p, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨root, hroot, ?_⟩
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · subst q
    simpa [SpatialInterval.oneDimForestCell] using
      (domain.uniformRoot rootCount root).dyadicDescendant_append_Icc_subset
        p suffix

end SpaceTimeOptimality.Optimality
