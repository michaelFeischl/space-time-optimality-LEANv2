module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosure
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The additive structure inherited from Mathlib smooth test functions. -/
@[instance_reducible, instance] noncomputable def instAddCommGroupSpatialTestFunction (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    AddCommGroup (SpatialTestFunction n Ω) := by
  unfold SpatialTestFunction
  infer_instance

end SpaceTimeOptimality.Optimality
