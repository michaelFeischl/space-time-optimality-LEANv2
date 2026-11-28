module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedGradientDefect
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauBoundedDefectSourceIdentityInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearApply

/-! The literal physical gradient defect equals the complete source interpolation error. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatPhysicalSourceGradientDefectInternal_ae
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
    (s : Fin I.slabCount)
    (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0}) :
    let G := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) P.val
    ∀ᵐ t ∂volume.restrict (I.slab s), ∀ ht : t ∈ I.slab s,
      heatPhysicalSourceGradientDefectInternal n Ω I j s P t =
        SpatialH10.gradient n Ω (PolynomialModule.eval t P.val) -
          (I.rightRadauInterpolation s j (SpatialVectorL2 n Ω)
            ⟨fun u : I.slab s => PolynomialModule.eval u.val G,
              (heatTemporalPolynomial_eval_continuous_internal G).comp continuous_subtype_val⟩).val
            ⟨t, ht⟩ := by
  intro G
  have hG : ∀ m, j + 2 < m → G.coeff m = 0 := by
    intro m hm
    change (spatialH10GradientLinear n Ω) (P.val.coeff m) = 0
    rw [P.property m hm, map_zero]
  filter_upwards [I.radauSourcePolynomialDefectLpInternal_ae s j ⟨G, hG⟩] with t he
  intro ht
  have hgrad : PolynomialModule.eval t G =
      SpatialH10.gradient n Ω (PolynomialModule.eval t P.val) :=
    (PolynomialModule.eval_map ℝ (spatialH10GradientLinear n Ω) P.val t).trans
      (spatialH10GradientLinear_apply n Ω _)
  exact (he ht).trans (congrArg (fun y : SpatialVectorL2 n Ω => y - _) hgrad)

end SpaceTimeOptimality.Optimality
