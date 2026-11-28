module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMesh
public import Mathlib.Data.List.Range

public section

namespace SpaceTimeOptimality.Optimality

/-- The physical leaf intervals of a finite one-dimensional midpoint mesh. -/
@[expose] noncomputable def OneDimForestMesh.cells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : List SpatialInterval :=
  let rec leafPaths : BinaryTree Unit → List (List Bool)
    | .nil => [[]]
    | .node _ left right =>
        (leafPaths left).map (false :: ·) ++
          (leafPaths right).map (true :: ·)
  (List.finRange rootCount.val).flatMap fun root =>
    (leafPaths (M.refinement root)).map fun path =>
      domain.oneDimForestCell rootCount root path

end SpaceTimeOptimality.Optimality
