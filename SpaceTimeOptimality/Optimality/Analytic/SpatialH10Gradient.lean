module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique vector `L²(Ω)` gradient partner of a value in the nominal
spatial `H₀¹(Ω)` carrier. -/
@[expose] noncomputable def SpatialH10.gradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) : SpatialVectorL2 n Ω :=
  Classical.choose (SpatialH10.existsUniqueGradient n Ω u)

end SpaceTimeOptimality.Optimality
