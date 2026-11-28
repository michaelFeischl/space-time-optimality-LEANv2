module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMeshWellDefined

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- The first uniform one-dimensional floor mesh above the fixed base generation. -/
@[expose] noncomputable def mesh
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) :
    OneDimForestMesh domain rootCount :=
  oneDimUniformGenerationMesh domain rootCount
    (gStar + offset domain rootCount gStar Cgrad CrCFL s)

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
