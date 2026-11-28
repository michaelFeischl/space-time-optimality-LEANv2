module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleEquiv
public import Mathlib.Algebra.Module.TransferInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

@[instance_reducible, instance] noncomputable def instAddCommGroupSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    AddCommGroup (SpatialH10 n Ω) :=
  (spatialH10SubmoduleEquiv n Ω).addCommGroup

end SpaceTimeOptimality.Optimality
