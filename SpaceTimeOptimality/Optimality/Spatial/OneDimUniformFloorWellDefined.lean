module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorQualifiesExists
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimUniformFloorWellDefined

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- The first qualifying offset above the fixed uniform generation exists uniquely. -/
theorem wellDefined
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) :
    ∃! q : ℕ, qualifies domain rootCount gStar Cgrad CrCFL s q ∧
      ∀ p < q, ¬ qualifies domain rootCount gStar Cgrad CrCFL s p :=

by exact SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider.wellDefined

end SpaceTimeOptimality.Optimality.OneDimUniformFloor

