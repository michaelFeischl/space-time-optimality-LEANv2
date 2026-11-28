module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap

/-! The physical weak gradient as a continuous linear map on H₀¹ with its
source gradient norm. The bound is proved from that norm, not assumed. -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

noncomputable def heatSpatialGradientCLM_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    SpatialH10 n Ω →L[ℝ] SpatialVectorL2 n Ω :=
  (spatialH10GradientLinear n Ω).mkContinuousOfExistsBound (by
    refine ⟨1, ?_⟩
    intro u
    rw [one_mul, spatialH10GradientLinear_apply,
      spatialH10_norm_eq_gradientNorm, SpatialH10.gradientNorm])

end SpaceTimeOptimality.Optimality
