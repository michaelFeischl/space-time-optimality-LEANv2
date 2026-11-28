module
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairs
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedIncrementInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakDerivativeUniquenessBridge

@[expose] public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- A finite-interval FTC value class has at most one L²(V*) derivative. -/
theorem heatBochnerH1VDualFTCPairs_derivative_unique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p q : HeatBochnerH1VDualFTCPairs n Ω tEnd)
    (hvalue : p.val.1 = q.val.1) : p.val.2 = q.val.2 := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let d : Lp (SpatialH10Dual n Ω) 2 μ := p.val.2
  let e : Lp (SpatialH10Dual n Ω) 2 μ := q.val.2
  obtain ⟨G, _hGc, hGae, hGinc⟩ := p.property
  obtain ⟨H, _hHc, hHae, hHinc⟩ := q.property
  have hGinc0 : ∀ t ∈ Icc (0 : ℝ) tEnd.val,
      G t - G 0 = ∫ x in (0 : ℝ)..t, (d x : SpatialH10Dual n Ω) := by
    intro t ht
    exact hGinc 0 ⟨le_refl 0, tEnd.property.le⟩ t ht
  have hHinc0 : ∀ t ∈ Icc (0 : ℝ) tEnd.val,
      H t - H 0 = ∫ x in (0 : ℝ)..t, (e x : SpatialH10Dual n Ω) := by
    intro t ht
    exact hHinc 0 ⟨le_refl 0, tEnd.property.le⟩ t ht
  have hGH : G =ᵐ[μ] H := by
    filter_upwards [hGae, hHae] with t hGt hHt
    rw [hGt, hHt, hvalue]
  have hde : d = e := by
    apply heatDualLp_eq_of_vector_test_integrals_internal n Ω tEnd
    intro φ
    calc
      (∫ t : ℝ, (φ t) • d t ∂μ) =
          -(∫ t : ℝ, (deriv φ t) • G t ∂μ) :=
        heatReflectedPrimitive_compactTestIBP_internal
          0 tEnd.val tEnd.property d G hGinc0 φ
      _ = -(∫ t : ℝ, (deriv φ t) • H t ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hGH] with t ht
        rw [ht]
      _ = (∫ t : ℝ, (φ t) • e t ∂μ) :=
        (heatReflectedPrimitive_compactTestIBP_internal
          0 tEnd.val tEnd.property e H hHinc0 φ).symm
  exact hde

end SpaceTimeOptimality.Optimality
