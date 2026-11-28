module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralDualNormComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralHilbertLiftEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal

/-! Physical energy conversion at the exact actual mass-projector stability site. -/
public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- The actual Lp integral comparison applies to any actual L2 representative,
with the representative equality derived internally. -/
theorem PlaneNVBMeshV2.pivotIntegral_function_le_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1 ≤ q})
    (Cstb : {c : ℝ // 0 < c}) (hs : M.FullMassProjectorStabilityAtInternal p Cstb) :
    let S := planeNVBConformingFESubmoduleInternal p M
    let J := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp S.subtypeL
    ∀ (a b : ℝ) (f : ℝ → S) (hf : MemLp f 2 (volume.restrict (Ioo a b))),
      (∫ t in Ioo a b,
        ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω (f t).val.value.val‖^2) ≤
      Cstb.val^2 * (∫ t in Ioo a b, ‖(innerSL ℝ (J (f t))).comp J‖^2) := by
  intro S J a b f hf
  have h := (M.pivotIntegral_comparison_internal p Cstb hs a b (hf.toLp f)).2
  have hfull : (∫ t in Ioo a b,
      ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω ((hf.toLp f) t).val.value.val‖^2) =
      ∫ t in Ioo a b,
        ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω (f t).val.value.val‖^2 := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have hrestricted : (∫ t in Ioo a b, ‖(innerSL ℝ (J ((hf.toLp f) t))).comp J‖^2) =
      ∫ t in Ioo a b, ‖(innerSL ℝ (J (f t))).comp J‖^2 := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  rw [hfull,hrestricted] at h
  exact h

/-- All four physical cell energies are controlled by their exact restricted
counterparts, using only the actual projector site and the actual L2 derivative. -/
theorem PlaneNVBMeshV2.spectralLift_physicalEnergy_le_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1 ≤ q})
    (Cstb : {c : ℝ // 0 < c}) (hs : M.FullMassProjectorStabilityAtInternal p Cstb) :
    let S := planeNVBConformingFESubmoduleInternal p M
    let J := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp S.subtypeL
    ∀ (a b : ℝ) (C W : PolynomialModule ℝ S) (v : ℝ → S)
      (G : Lp S 2 (volume.restrict (Ioo a b))),
      ((∫ t in Ioo a b, ‖(PolynomialModule.eval t C).val‖^2) +
       (∫ t in Ioo a b, ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
         (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)).val.value.val‖^2) +
       (∫ t in Ioo a b, ‖(PolynomialModule.eval t W-v t).val‖^2) +
       (∫ t in Ioo a b, ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
         (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)-G t).val.value.val‖^2)) ≤
      max 1 (Cstb.val^2) *
        ((∫ t in Ioo a b, ‖PolynomialModule.eval t C‖^2) +
         (∫ t in Ioo a b, ‖(innerSL ℝ (J
           (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)))).comp J‖^2) +
         (∫ t in Ioo a b, ‖PolynomialModule.eval t W-v t‖^2) +
         (∫ t in Ioo a b, ‖(innerSL ℝ (J
           (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)-G t))).comp J‖^2)) := by
  intro S J a b C W v G
  have hmem : MemLp (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C))
      2 (volume.restrict (Ioo a b)) := heatSpectral_continuousOn_memLp_Ioo_internal
        (heatTemporalPolynomial_eval_continuous_internal _).continuousOn
  have h1 := M.pivotIntegral_function_le_internal p Cstb hs a b _ hmem
  have h2 := M.pivotIntegral_function_le_internal p Cstb hs a b _ (hmem.sub (Lp.memLp G))
  let A := ∫ t in Ioo a b, ‖PolynomialModule.eval t C‖^2
  let B := ∫ t in Ioo a b, ‖PolynomialModule.eval t W-v t‖^2
  let D := ∫ t in Ioo a b, ‖(innerSL ℝ (J
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)))).comp J‖^2
  let E := ∫ t in Ioo a b, ‖(innerSL ℝ (J
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal C)-G t))).comp J‖^2
  have hA : 0 ≤ A := integral_nonneg (fun t => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun t => sq_nonneg _)
  have hD : 0 ≤ D := integral_nonneg (fun t => sq_nonneg _)
  have hE : 0 ≤ E := integral_nonneg (fun t => sq_nonneg _)
  have hma : A ≤ max 1 (Cstb.val^2)*A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (Cstb.val^2)) hA
  have hmb : B ≤ max 1 (Cstb.val^2)*B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (Cstb.val^2)) hB
  have hmd := mul_le_mul_of_nonneg_right (le_max_right 1 (Cstb.val^2)) hD
  have hme := mul_le_mul_of_nonneg_right (le_max_right 1 (Cstb.val^2)) hE
  have h := add_le_add (add_le_add (add_le_add hma (h1.trans hmd)) hmb) (h2.trans hme)
  exact h.trans_eq (by change _ = max 1 (Cstb.val^2)*(A+D+B+E); ring)

end SpaceTimeOptimality.Optimality
