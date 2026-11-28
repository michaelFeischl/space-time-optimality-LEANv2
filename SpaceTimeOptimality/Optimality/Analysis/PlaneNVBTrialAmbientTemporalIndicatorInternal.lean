module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal

/-! Temporal estimator comparison with an ambient comparison polynomial. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- Compare the physical temporal estimator of a slab trial with that of a
degree-bounded ambient polynomial for the same original load. The perturbation
is measured in the slab's physical L²-in-time H¹₀ norm. -/
theorem planeNVBFETimeIndicator_le_ambientPolynomial_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I₀ I : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ I)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
    (W : PolynomialModule ℝ (SpatialH10 n₂ Ω)) (hW : ∀ m, j+2 < m → W.coeff m = 0)
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f) (η : NNReal)
    (hη : IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω I j i W f η) :
    let U := planeNVBFETimeAmbientPolynomialInternal I j M p i B
    let c := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
    (planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf : ℝ) ≤
      2*(η : ℝ) + 2*c^2 *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) (W-U)‖^2 := by
  intro U c
  have hU (m) (hm : j+2 < m) : U.coeff m = 0 := by
    change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (B.val.coeff m)=0
    rw [B.property.1 m hm,map_zero]
  let ηB := planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf
  let G := spatialH10GradientLinear n₂ Ω
  let h := I.cut_strictMono i.castSucc_lt_succ
  let E := ‖heatPolynomialModule_evalLp_Ioc_internal _ _ h (W-U)‖
  have gradSq : ‖heatPolynomialModule_evalLp_Ioc_internal _ _ h (PolynomialModule.map ℝ G (W-U))‖^2 = E^2 := by
    dsimp only [E]
    rw [oneDimDirichletPolynomial_evalLp_sq_internal,oneDimDirichletPolynomial_evalLp_sq_internal]
    apply intervalIntegral.integral_congr
    intro t _
    change ‖PolynomialModule.eval t (PolynomialModule.map ℝ G (W-U))‖^2 = ‖PolynomialModule.eval t (W-U)‖^2
    rw [show PolynomialModule.eval t (PolynomialModule.map ℝ G (W-U)) = G (PolynomialModule.eval t (W-U)) from
      PolynomialModule.eval_map ℝ G (W-U) t]
    exact congrArg (·^2) (spatialH10_norm_eq_gradientNorm n₂ Ω (PolynomialModule.eval t (W-U))).symm
  have grad : ‖heatPolynomialModule_evalLp_Ioc_internal _ _ h (PolynomialModule.map ℝ G (W-U))‖ = E :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp gradSq
  have hpert := heatPhysicalTemporal_indicators_perturbation_internal n₂ Ω I j i W U hW hU f η ηB
    hη (planeNVBFETimeIndicatorSq_spec_internal I₀ I j hI M p i B f hf)
  change |Real.sqrt η.val-Real.sqrt ηB.val| ≤ c*‖heatPolynomialModule_evalLp_Ioc_internal _ _ h
    (PolynomialModule.map ℝ G (W-U))‖ at hpert
  rw [grad,abs_sub_comm] at hpert
  have hle : Real.sqrt ηB.val ≤ Real.sqrt η.val+c*E := by
    linarith only [(le_abs_self (Real.sqrt ηB.val-Real.sqrt η.val)).trans hpert]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt ηB.property] at hsq
  change ηB.val ≤ 2*η.val+2*c^2*E^2
  nlinarith only [hsq,Real.sq_sqrt η.property,sq_nonneg (Real.sqrt η.val-c*E)]

end SpaceTimeOptimality.Optimality
