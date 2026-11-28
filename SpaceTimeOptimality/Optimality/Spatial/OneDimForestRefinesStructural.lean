module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementPhysicalForward
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementPhysicalConverse
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment

public section

namespace SpaceTimeOptimality.Optimality

/-- Physical cell containment is exactly finite midpoint refinement on the
fixed uniform-root forest, with no grading assumption. -/
theorem OneDimForestMesh.refines_iff_structurallyRefines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    M.Refines N ↔ M.StructurallyRefines N := by
  constructor
  · intro h
    apply M.structurallyRefines_of_cells_contained
    intro c hc
    obtain ⟨d, hd, hsub⟩ := h c hc
    exact ⟨d, hd, (c.oneDimClosedCell_subset_iff_Icc_subset d).mp hsub⟩
  · intro h c hc
    obtain ⟨d, hd, hsub⟩ := M.structuralRefinement_cells_contained N h c hc
    exact ⟨d, hd, (c.oneDimClosedCell_subset_iff_Icc_subset d).mpr hsub⟩

end SpaceTimeOptimality.Optimality
