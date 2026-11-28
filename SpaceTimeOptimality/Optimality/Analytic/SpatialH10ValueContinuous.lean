module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Dual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The value embedding is continuous by the proved closed-graph Poincaré estimate. -/
noncomputable def spatialH10ValueContinuousInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [hΩ : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    SpatialH10 n Ω →L[ℝ] SpatialL2 n Ω :=
  (spatialH10ValueLinear n Ω).mkContinuousOfExistsBound (by
    let R := Classical.choose (hΩ.out.subset_ball_lt 0 0)
    have hR : 0 < R := (Classical.choose_spec (hΩ.out.subset_ball_lt 0 0)).1
    have hball : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆
        Metric.ball 0 R := (Classical.choose_spec
          (hΩ.out.subset_ball_lt 0 0)).2
    refine ⟨2 * R, ?_⟩
    intro u
    rw [spatialH10ValueLinear_apply, spatialH10_norm_eq_gradientNorm,
      SpatialH10.gradientNorm]
    exact spatialSmoothGraphClosure_value_norm_le_gradient_norm n Ω hR hball
      u.value.val (u.gradient n Ω)
      ((SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl))

end SpaceTimeOptimality.Optimality
