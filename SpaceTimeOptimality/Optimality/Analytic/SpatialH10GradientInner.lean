module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGradientPairing

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The gradient L² inner product on nominal spatial `H₀¹` values. -/
@[expose] noncomputable def SpatialH10.gradientInner
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u v : SpatialH10 n Ω) : ℝ :=
  inner ℝ (u.gradient n Ω) (v.gradient n Ω)

end SpaceTimeOptimality.Optimality
