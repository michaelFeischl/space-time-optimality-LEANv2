module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical normed additive structure on vector `L²(Ω; ℝⁿ)`. -/
@[instance_reducible, instance] noncomputable def instNormedAddCommGroupSpatialVectorL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    NormedAddCommGroup (SpatialVectorL2 n Ω) := by
  unfold SpatialVectorL2
  infer_instance

end SpaceTimeOptimality.Optimality
