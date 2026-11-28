module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalPivotSlabInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal

/-! Source graph-norm control of the actual core spatial projection
error's time derivative using the physical reverse-CFL bound. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem planeNVBSpatialTransfer_coreDerivative_internal
    (p : {q : ℕ // 1≤q}) (h : PlaneNVBLocalScottZhangFamilyInternal a p) (Cr : ℝ) (hr : 0≤Cr)
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (a₀ b : ℝ) (hab : a₀<b)
    (hd : ∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior^2≤Cr*(b-a₀))
    (k : ℕ) (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hW : ∀ l,k<l → W.coeff l=0) :
    let P := M.localAmbientMassProjectorInternal p
    let E := PolynomialModule.map ℝ ((ContinuousLinearMap.id ℝ _-P).toLinearMap) W
    let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
      (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    let B := planeNVBLocalPivotConstantInternal a p h*Cr
    ‖J.compLp (heatPolynomialModule_evalLp_Ioc_internal a₀ b hab (heatPolynomialModuleDerivativeInternal E))‖^2≤
      B^2*heatTemporalInverseSquaredConstantInternal k*‖heatPolynomialModule_evalLp_Ioc_internal a₀ b hab E‖^2 := by
  intro P E J B
  have hz (t : ℝ) : M.massProjectorInternal p (PolynomialModule.eval t E)=0 := by
    rw [show PolynomialModule.eval t E=_ from PolynomialModule.eval_map ℝ _ W t]
    change M.massProjectorInternal p (PolynomialModule.eval t W-(M.massProjectorInternal p (PolynomialModule.eval t W)).val)=0
    rw [map_sub,M.localMassProjector_fixes_internal p,sub_self]
  have hder (t : ℝ) : M.massProjectorInternal p (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal E))=0 := by
    let Q := M.massProjectorInternal p
    have h' := Q.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal E t)
    change HasDerivAt (fun s => M.massProjectorInternal p (PolynomialModule.eval s E)) _ t at h'
    rw [funext hz] at h'
    exact h'.unique (hasDerivAt_const t 0)
  have hdeg (l) (hl : k<l) : E.coeff l=0 := by
    change W.coeff l-P (W.coeff l)=0
    rw [hW l hl,map_zero,sub_zero]
  let D := heatPolynomialModule_evalLp_Ioc_internal a₀ b hab (heatPolynomialModuleDerivativeInternal E)
  have hnorm : ‖J.compLp D‖≤(B*(b-a₀))*‖D‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [J.coeFn_compLp D,(heatPolynomialModule_eval_memLp_Ioc_internal (heatPolynomialModuleDerivativeInternal E) a₀ b hab).coeFn_toLp] with t h₁ h₂
    rw [h₁,show D t=PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal E) from h₂]
    exact M.localPivot_reverseCFL_internal p h (b-a₀) Cr (sub_nonneg.mpr hab.le) hr hd _ (hder t)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,mul_pow,mul_assoc] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left (heatPolynomialModule_derivative_L2_inverse_internal a₀ b hab k E hdeg)
    (sq_nonneg B)).trans_eq (mul_assoc _ _ _).symm)

end SpaceTimeOptimality.Optimality
