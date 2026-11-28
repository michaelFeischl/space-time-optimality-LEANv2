module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphUniqueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Internal value-domain construction: scalar `L²(Ω)` values admitting a
vector `L²(Ω)` partner in the closure of the smooth compactly supported
value-gradient graph. This is not the paper's completed normed `H₀¹(Ω)` carrier. -/
@[expose] def SpatialH10ValueDomain
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) : Type :=
  {u : SpatialL2 n Ω //
    ∃ g : SpatialVectorL2 n Ω, (u, g) ∈ spatialSmoothGraphClosure n Ω}

end SpaceTimeOptimality.Optimality
