module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomainEquivSubmoduleDef
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueEquiv
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The only algebra transport route for the nominal wrapper. -/
noncomputable def spatialH10SubmoduleEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω ≃ spatialH10ValueSubmodule n Ω :=
  (SpatialH10.valueEquiv n Ω).trans (spatialH10ValueDomainEquivSubmodule n Ω)

end SpaceTimeOptimality.Optimality
