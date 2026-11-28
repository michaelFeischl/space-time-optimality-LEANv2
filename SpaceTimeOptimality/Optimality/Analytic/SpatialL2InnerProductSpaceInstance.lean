module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2NormedSpaceInstance
public import Mathlib.Analysis.InnerProductSpace.Continuous
@[expose] public section
open TopologicalSpace MeasureTheory Filter
namespace SpaceTimeOptimality.Optimality

/-- The canonical inner-product structure on scalar spatial `L²`. -/
@[instance_reducible, instance] noncomputable def instInnerProductSpaceSpatialL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    InnerProductSpace ℝ (SpatialL2 n Ω) := by
  unfold SpatialL2
  infer_instance

end SpaceTimeOptimality.Optimality
