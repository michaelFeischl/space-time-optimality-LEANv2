module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinear
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleLinearEquiv

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique gradient as a real linear map on the nominal wrapper. -/
noncomputable def spatialH10GradientLinear
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω →ₗ[ℝ] SpatialVectorL2 n Ω :=
  (spatialH10ValueSubmodule.gradientLinear n Ω).comp
    (spatialH10SubmoduleLinearEquiv n Ω).toLinearMap

end SpaceTimeOptimality.Optimality
