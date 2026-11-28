module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationEquation
public import SpaceTimeOptimality.Optimality.Spatial.OneDimAdmissibleComparisonMesh
import SpaceTimeOptimality.Optimality.Analytic.Providers.OneDimRadauCollocationSolver

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The fixed one-dimensional Radau problem on a generated admissible mesh
has a unique trial solution for every model load and initial H datum. -/
theorem oneDimRadauCollocation_existsUnique
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd)
    (_hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    ∃! u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q.val p k,
      oneDimRadauCollocationEquation domain rootCount tEnd Q.val p k load u₀ u :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimRadauCollocation_existsUnique

end SpaceTimeOptimality.Optimality

