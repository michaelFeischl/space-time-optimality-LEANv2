module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The source gradient norm formula on a nominal spatial `H₀¹` value. -/
@[expose] noncomputable def SpatialH10.gradientNorm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) : ℝ :=
  ‖u.gradient n Ω‖

end SpaceTimeOptimality.Optimality
