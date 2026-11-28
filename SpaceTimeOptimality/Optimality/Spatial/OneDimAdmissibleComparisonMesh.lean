module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementInternal

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The source's one-dimensional comparison class: all finite midpoint/equal-section
refinements of the fixed initial mesh that satisfy final admissibility. Spatial
comparison meshes may be ungraded. -/
def OneDimAdmissibleComparisonMesh
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (k : {k : ℕ // 2 ≤ k})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) : Type :=
  {Q : OneDimSpaceTimeMesh domain rootCount tEnd //
    Q₀.Reachable k Q ∧ Q.IsAdmissible Cgrad CrCFL}

end SpaceTimeOptimality.Optimality
