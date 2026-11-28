module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2NormedSpaceInstance
public import Mathlib.Analysis.InnerProductSpace.Continuous
@[expose] public section
open TopologicalSpace MeasureTheory Filter
namespace SpaceTimeOptimality.Optimality

/-- The canonical inner-product structure on vector-valued spatial `L²`. -/
@[instance_reducible, instance] noncomputable def instInnerProductSpaceSpatialVectorL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    InnerProductSpace ℝ (SpatialVectorL2 n Ω) := by
  unfold SpatialVectorL2
  infer_instance

end SpaceTimeOptimality.Optimality
