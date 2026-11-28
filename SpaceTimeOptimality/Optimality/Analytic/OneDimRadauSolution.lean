module

public import SpaceTimeOptimality.Optimality.Frozen.OneDimRadauCollocationSolver

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The discrete heat solution on the specified generated admissible interval mesh. -/
@[expose] noncomputable def oneDimRadauSolution
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd)
    (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q.val p k :=
  Classical.choose (oneDimRadauCollocation_existsUnique
    domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀)

end SpaceTimeOptimality.Optimality
