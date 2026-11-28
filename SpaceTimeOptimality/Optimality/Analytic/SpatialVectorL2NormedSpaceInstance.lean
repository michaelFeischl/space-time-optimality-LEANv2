module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2NormedGroupInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical real scalar action on vector `L²(Ω; ℝⁿ)`. -/
@[instance_reducible, instance] noncomputable def instNormedSpaceSpatialVectorL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    NormedSpace ℝ (SpatialVectorL2 n Ω) := by
  unfold SpatialVectorL2
  infer_instance

end SpaceTimeOptimality.Optimality
