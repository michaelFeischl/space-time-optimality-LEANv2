module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorWellDefined

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- The unique first qualifying offset above the fixed uniform generation. -/
@[expose] noncomputable def offset
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) : ℕ :=
  Classical.choose (wellDefined domain rootCount gStar Cgrad CrCFL s)

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
