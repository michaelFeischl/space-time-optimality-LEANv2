module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalDeepReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalPerturbationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialYoungInternal

/-! Temporal reduction after recomputation on arbitrary descendants of a
removed slab. The perturbation is the actual gradient of the polynomial change. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatPhysicalTemporal_recomputedParent_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P U : TimePartition T) (j : ℕ)
    (refine : P.IsEqualMSectionRefinement ⟨j+2, by omega⟩ U)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount))
    (contained : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (removed : ∀ q, P.slab i ≠ U.slab q)
    (u : PolynomialModule ℝ (SpatialH10 n Ω))
    (v : Fin U.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ m, j+2 < m → u.coeff m = 0)
    (hv : ∀ q m, j+2 < m → (v q).coeff m = 0)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : NNReal) (ηfine : Fin U.slabCount → NNReal)
    (hη : IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i u f η)
    (hηfine : ∀ q, IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q (v q) f (ηfine q))
    (δ : ℝ) (hδ : 0 < δ) :
    (∑ q : S, (ηfine q.val).val) ≤
      (1+δ) * (η.val / (temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2) +
      (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
        ∑ q : S, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.val.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q.val-u))‖^2 := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨w, hw, reduction⟩ := heatPhysicalTemporal_removedParent_internal n Ω P U j
    refine i S contained removed u f η hη
  let mass (q : S) := ‖heatPhysicalGradientDefectInternal n Ω U j q.val u‖^2 +
    heatSlabDataOscillationInternal j _ _ (U.cut_strictMono q.val.castSucc_lt_succ) (w q)
  have nonneg (q : S) : 0 ≤ mass q := add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)
  let C := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
  let changeNorm (q : S) := ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.val.castSucc_lt_succ)
    (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q.val-u))‖
  have localBound (q : S) : (ηfine q.val).val ≤
      (1+δ) * mass q + (1+1/δ) * C^2 * (changeNorm q)^2 := by
    have fixed : IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q.val u f ⟨mass q, nonneg q⟩ :=
      ⟨w q, hw q, rfl⟩
    have perturbation := heatPhysicalTemporal_indicators_perturbation_internal n Ω U j q.val
      (v q.val) u (hv q.val) hu f (ηfine q.val) ⟨mass q, nonneg q⟩ (hηfine q.val) fixed
    have upper : Real.sqrt (ηfine q.val).val ≤ Real.sqrt (mass q) + C * changeNorm q := by
      have bound := (le_abs_self _).trans perturbation
      exact sub_le_iff_le_add'.mp bound
    have young := heatIndicator_sq_young_internal (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hδ upper
    rw [Real.sq_sqrt (ηfine q.val).property, Real.sq_sqrt (nonneg q), mul_pow] at young
    simpa only [mul_assoc] using young
  have summed := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset S)) => localBound q)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  exact summed.trans (add_le_add
    (mul_le_mul_of_nonneg_left reduction (by linarith : 0 ≤ 1+δ)) le_rfl)

/-- A retained time slab has coefficient one in the old squared indicator,
with the same sharp perturbation constant as the subdivided slabs. -/
theorem heatPhysicalTemporal_recomputedRetained_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P U : TimePartition T) (j : ℕ)
    (i : Fin P.slabCount) (q : Fin U.slabCount) (same : U.slab q = P.slab i)
    (u v : PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ m, j+2 < m → u.coeff m = 0) (hv : ∀ m, j+2 < m → v.coeff m = 0)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) (η ηfine : NNReal)
    (hη : IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i u f η)
    (hηfine : IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q v f ηfine)
    (δ : ℝ) (hδ : 0 < δ) :
    ηfine.val ≤ (1+δ)*η.val +
      (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v-u))‖^2 := by
  have fixed := heatPhysicalTemporal_retainedParent_internal n Ω P U j i q same u f η hη
  have bound := heatPhysicalTemporal_indicators_perturbation_internal n Ω U j q v u hv hu f ηfine η hηfine fixed
  have upper := sub_le_iff_le_add'.mp ((le_abs_self _).trans bound)
  have young := heatIndicator_sq_young_internal (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hδ upper
  rw [Real.sq_sqrt ηfine.property, Real.sq_sqrt η.property, mul_pow] at young
  simpa only [mul_assoc] using young

end SpaceTimeOptimality.Optimality
