module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimTemporalIndicatorPerturbationInternal

/-! The sharp temporal indicator perturbation on a fixed physical slab.
The data term is shared and the gradient defect changes linearly. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ) (s : Fin I.slabCount)

/-- Uniform slab perturbation for degree-k physical trials with any common
nonnegative data oscillation, with the source's sharp constant. -/
theorem heatPhysicalTemporal_perturbation_internal
    (u v : PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ m, j+2 < m → u.coeff m = 0)
    (hv : ∀ m, j+2 < m → v.coeff m = 0) (d : ℝ) (hd : 0 ≤ d) :
    |Real.sqrt (‖heatPhysicalGradientDefectInternal n Ω I j s u‖^2 + d) -
      Real.sqrt (‖heatPhysicalGradientDefectInternal n Ω I j s v‖^2 + d)| ≤
      Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono s.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (u-v))‖ := by
  let U := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) u
  let V := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) v
  have hU (m) (hm : j+2 < m) : U.coeff m = 0 := by
    change spatialH10GradientLinear n Ω (u.coeff m) = 0
    rw [hu m hm, map_zero]
  have hV (m) (hm : j+2 < m) : V.coeff m = 0 := by
    change spatialH10GradientLinear n Ω (v.coeff m) = 0
    rw [hv m hm, map_zero]
  have hsub (m) (hm : j+2 < m) : (U-V).coeff m = 0 := by
    change U.coeff m - V.coeff m = 0
    rw [hU m hm, hV m hm, sub_self]
  have stability := I.radauPolynomialDefectLpInternal_norm_le_sharp s j (U-V) hsub
  have perturbation := heatNormDataPerturbation_internal
    (I.radauPolynomialDefectLpInternal s j U) (I.radauPolynomialDefectLpInternal s j V) d hd
  rw [I.radauPolynomialDefectLpInternal_sub s j U V hU hV] at perturbation
  have linear : PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (u-v) = U-V := map_sub _ _ _
  rw [linear]
  exact perturbation.trans stability

/-- Both temporal indicators use the same original load. Their perturbation
is controlled entirely by the physical spatial gradient of the trial change. -/
theorem heatPhysicalTemporal_indicators_perturbation_internal
    (u v : PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ m, j+2 < m → u.coeff m = 0)
    (hv : ∀ m, j+2 < m → v.coeff m = 0)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (ηu ηv : NNReal)
    (hηu : IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j s u f ηu)
    (hηv : IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j s v f ηv) :
    |Real.sqrt ηu.val - Real.sqrt ηv.val| ≤
      Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono s.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (u-v))‖ := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨g, hg, eu⟩ := hηu
  obtain ⟨h, hh, ev⟩ := hηv
  have unique := hg.existsUnique_on_subinterval le_rfl (I.cut_strictMono s.castSucc_lt_succ) le_rfl
  obtain rfl : h = g := unique.unique hh hg
  rw [eu, ev]
  exact heatPhysicalTemporal_perturbation_internal n Ω I j s u v hu hv _
    (heatSlabDataOscillationInternal_nonneg ..)

end SpaceTimeOptimality.Optimality
