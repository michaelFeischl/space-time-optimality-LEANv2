module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementStructural
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinementCount

public section

namespace SpaceTimeOptimality.Optimality

/-- Structural midpoint refinement cannot reduce the total physical leaf count. -/
theorem OneDimForestMesh.cells_length_le_of_structurallyRefines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N : OneDimForestMesh domain rootCount}
    (hMN : M.StructurallyRefines N) : M.cells.length ≤ N.cells.length := by
  rw [M.cells_length_eq_sum_numLeaves, N.cells_length_eq_sum_numLeaves]
  have hbound (roots : List (Fin rootCount.val)) :
      (roots.map fun root => (M.refinement root).numLeaves).sum ≤
        (roots.map fun root => (N.refinement root).numLeaves).sum := by
    induction roots with
    | nil => simp
    | cons root rest ih =>
        simpa only [List.map_cons, List.sum_cons] using
          Nat.add_le_add (OneDimTreeRefines.numLeaves_le (hMN root)) ih
  exact hbound (List.finRange rootCount.val)

end SpaceTimeOptimality.Optimality
