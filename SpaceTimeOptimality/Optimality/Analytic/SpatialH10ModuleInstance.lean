module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleAddEquiv
public import Mathlib.Algebra.Module.TransferInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

@[instance_reducible, instance] noncomputable def instModuleSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Module ℝ (SpatialH10 n Ω) :=
  (spatialH10SubmoduleAddEquiv n Ω).module ℝ

end SpaceTimeOptimality.Optimality
