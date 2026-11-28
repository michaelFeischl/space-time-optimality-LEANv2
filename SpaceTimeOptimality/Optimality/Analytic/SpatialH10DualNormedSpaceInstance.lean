module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedGroupInstance
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical real normed-space structure of the continuous-dual alias. -/
@[instance_reducible, instance] noncomputable def instNormedSpaceSpatialH10DualInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedSpace ℝ (SpatialH10Dual n Ω) := by
  unfold SpatialH10Dual
  infer_instance

end SpaceTimeOptimality.Optimality
