module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalTestPairing
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosure
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphClosureDirectionalInnerIBP

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The spatial integration-by-parts identity persists at every point of the actual
`L² × L²` closure of the smooth value-gradient graph. -/
theorem spatialSmoothGraphClosure_directional_inner_ibp
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialL2 n Ω) (g : SpatialVectorL2 n Ω)
    (hug : (u, g) ∈ spatialSmoothGraphClosure n Ω)
    (ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) :
    inner ℝ u (spatialDirectionalTestL2 n Ω ψ v) =
      -inner ℝ g (spatialScaledTestVectorL2 n Ω ψ v) :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphClosureDirectionalInnerIBP

end SpaceTimeOptimality.Optimality

