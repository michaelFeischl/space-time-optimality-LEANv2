module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical normed additive structure inherited from real `L²(Ω)`. -/
@[instance_reducible, instance] noncomputable def instNormedAddCommGroupSpatialL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    NormedAddCommGroup (SpatialL2 n Ω) := by
  unfold SpatialL2
  infer_instance

end SpaceTimeOptimality.Optimality
