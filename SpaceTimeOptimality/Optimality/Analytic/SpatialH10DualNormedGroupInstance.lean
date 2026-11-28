module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Dual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The operator normed-group structure of the real continuous-dual alias. -/
@[instance_reducible, instance] noncomputable def instNormedAddCommGroupSpatialH10DualInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedAddCommGroup (SpatialH10Dual n Ω) := by
  unfold SpatialH10Dual
  infer_instance

end SpaceTimeOptimality.Optimality
