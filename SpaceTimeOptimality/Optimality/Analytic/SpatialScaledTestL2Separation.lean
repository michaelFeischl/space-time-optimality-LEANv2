module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestVectorL2
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialScaledTestL2Separation

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Compactly supported smooth scalar tests, scaled in every Euclidean direction,
separate points of the actual vector-valued `L²(Ω)` space. -/
theorem spatialScaledTestVectorL2_separates
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (g : SpatialVectorL2 n Ω)
    (horth : ∀ (ψ : TestFunction Ω ℝ ⊤)
      (v : EuclideanSpace ℝ (Fin n.val)),
      inner ℝ g (spatialScaledTestVectorL2 n Ω ψ v) = 0) :
    g = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialScaledTestVectorL2Separates

end SpaceTimeOptimality.Optimality

