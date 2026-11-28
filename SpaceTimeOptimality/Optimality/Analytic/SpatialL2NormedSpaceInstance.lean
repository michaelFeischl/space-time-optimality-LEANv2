module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2NormedGroupInstance
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical real scalar action inherited from real `L²(Ω)`. -/
@[instance_reducible, instance] noncomputable def instNormedSpaceSpatialL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    NormedSpace ℝ (SpatialL2 n Ω) := by
  unfold SpatialL2
  infer_instance

end SpaceTimeOptimality.Optimality
