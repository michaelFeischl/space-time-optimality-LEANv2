module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ModuleInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The nominal wrapper is linearly equivalent to the reviewed exact value
submodule; its algebra is transported by this same map. -/
noncomputable def spatialH10SubmoduleLinearEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω ≃ₗ[ℝ] spatialH10ValueSubmodule n Ω :=
  (spatialH10SubmoduleAddEquiv n Ω).linearEquiv ℝ

end SpaceTimeOptimality.Optimality
