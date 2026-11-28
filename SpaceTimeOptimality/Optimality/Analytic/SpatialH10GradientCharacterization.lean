module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10GradientCharacterization

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A vector `L²(Ω)` class is the gradient of a nominal spatial `H₀¹(Ω)`
value exactly when it is its partner in the smooth graph closure. -/
theorem SpatialH10.mem_graph_iff_eq_gradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) (g : SpatialVectorL2 n Ω) :
    (u.value.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = u.gradient n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10MemGraphIffEqGradient

end SpaceTimeOptimality.Optimality

