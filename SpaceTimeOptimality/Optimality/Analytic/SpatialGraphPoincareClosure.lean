module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphPoincareNorm

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The smooth-test Poincaré estimate persists at every point of the actual
closed value-gradient graph in the product `L²` topology. -/
theorem spatialSmoothGraphClosure_value_norm_le_gradient_norm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆ Metric.ball 0 R)
    (u : SpatialL2 n Ω) (g : SpatialVectorL2 n Ω)
    (hug : (u, g) ∈ spatialSmoothGraphClosure n Ω) :
    ‖u‖ ≤ (2 * R) * ‖g‖ := by
  let s : Set (SpatialL2 n Ω × SpatialVectorL2 n Ω) :=
    {p | ‖p.1‖ ≤ (2 * R) * ‖p.2‖}
  have hs : IsClosed s := by
    exact isClosed_le continuous_fst.norm
      (continuous_const.mul continuous_snd.norm)
  have hrange : Set.range (spatialSmoothGraph n Ω) ⊆ s := by
    rintro p ⟨φ, rfl⟩
    exact spatialSmoothGraph_value_norm_le_two_mul_radius_mul_gradient_norm
      n Ω hR hΩ φ
  have hclosure : closure (Set.range (spatialSmoothGraph n Ω)) ⊆ s :=
    closure_minimal hrange hs
  change (u, g) ∈ closure (Set.range (spatialSmoothGraph n Ω)) at hug
  exact hclosure hug

end SpaceTimeOptimality.Optimality
