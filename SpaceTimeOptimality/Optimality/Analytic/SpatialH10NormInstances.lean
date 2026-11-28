module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientNorm
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInner
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InnerProductSpaceInstance

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The installed norm is exactly the source gradient norm formula. -/
theorem spatialH10_norm_eq_gradientNorm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : SpatialH10 n Ω) :
    ‖u‖ = u.gradientNorm n Ω := by
  rw [SpatialH10.gradientNorm, ← spatialH10GradientLinear_apply n Ω u]
  rfl

/-- The installed real inner product is exactly the gradient pairing. -/
theorem spatialH10_inner_eq_gradientInner
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u v : SpatialH10 n Ω) :
    inner ℝ u v = u.gradientInner n Ω v := by
  rw [SpatialH10.gradientInner,
    ← spatialH10GradientLinear_apply n Ω u,
    ← spatialH10GradientLinear_apply n Ω v]
  rfl

/-- Distance on the nominal carrier is gradient difference in vector `L²`. -/
theorem spatialH10_dist_eq_gradient_sub
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u v : SpatialH10 n Ω) :
    dist u v = ‖u.gradient n Ω - v.gradient n Ω‖ := by
  rw [dist_eq_norm, spatialH10_norm_eq_gradientNorm,
    SpatialH10.gradientNorm, ← spatialH10GradientLinear_apply n Ω (u - v),
    map_sub, spatialH10GradientLinear_apply n Ω u,
    spatialH10GradientLinear_apply n Ω v]

end SpaceTimeOptimality.Optimality
