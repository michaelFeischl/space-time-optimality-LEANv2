module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleLinearEquiv
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The nominal value embedding as a real linear map into scalar `L²`. -/
noncomputable def spatialH10ValueLinear
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω →ₗ[ℝ] SpatialL2 n Ω :=
  (spatialH10ValueSubmodule n Ω).subtype.comp
    (spatialH10SubmoduleLinearEquiv n Ω).toLinearMap

end SpaceTimeOptimality.Optimality
