module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferEndpointTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalPivotSlabInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentLeftEndpointInternal

/-! The graph energy of the actual affine correction at both physical
endpoints is bounded uniformly by the core projector's slab energy error. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem endpoints_sq (s C D E l r x y : ℝ) (hs : 0≤s) (hl : 0≤l) (hr : 0≤r)
    (hx : l≤C*x) (hy : r≤C*y) (h₁ : s*x^2≤D*E) (h₂ : s*y^2≤D*E) :
    s*(l^2+r^2)≤2*C^2*D*E := by
  have one (v w : ℝ) (hv : 0≤v) (hw : v≤C*w) (h : s*w^2≤D*E) :
      s*v^2≤C^2*(D*E) := by
    have le := pow_le_pow_left₀ hv hw 2
    rw [mul_pow] at le
    exact (mul_le_mul_of_nonneg_left le hs).trans
      ((by ring : s*(C^2*w^2)=C^2*(s*w^2)).le.trans (mul_le_mul_of_nonneg_left h (sq_nonneg C)))
  rw [mul_add]
  exact (add_le_add (one l x hl hx h₁) (one r y hr hy h₂)).trans_eq (by ring)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem planeNVBSpatialTransfer_correction_energy_internal
    (p : {q : ℕ // 1≤q}) (h : PlaneNVBLocalScottZhangFamilyInternal a p) (C Cr : ℝ) (hr : 0≤Cr)
    (L M R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (hL : (L.overlay M).localMassProjectorStableInternal p C) (hR : (M.overlay R).localMassProjectorStableInternal p C)
    (a₀ b : ℝ) (hab : a₀<b)
    (hd : ∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior^2≤Cr*(b-a₀))
    (k : ℕ) (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hW : ∀ l,k<l → W.coeff l=0) :
    let P := M.localAmbientMassProjectorInternal p
    let E := PolynomialModule.map ℝ ((ContinuousLinearMap.id ℝ _-P).toLinearMap) W
    let Q := planeNVBSpatialTransferEndpointTrialInternal L M R p a₀ b W
    let c := Q-PolynomialModule.map ℝ P.toLinearMap W
    let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
      (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    let B := planeNVBLocalPivotConstantInternal a p h*Cr
    (∫ t in a₀..b,‖PolynomialModule.eval t c‖^2)+
      (∫ t in a₀..b,‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal c))‖^2)≤
      (2*(1+B^2))*(2*C^2*((k:ℝ)+1)^2*‖heatPolynomialModule_evalLp_Ioc_internal a₀ b hab E‖^2) := by
  intro P E Q c J B
  let s := b-a₀
  let wL := PolynomialModule.eval a₀ W
  let wR := PolynomialModule.eval b W
  let dL := (L.overlay M).localAmbientMassProjectorInternal p wL-P wL
  let dR := (M.overlay R).localAmbientMassProjectorInternal p wR-P wR
  have spaces := L.localEndpointOverlaySpaces_internal M R p
  have hleft := M.localEndpointDiscrepancy_internal (L.overlay M) p spaces.1 C hL wL
  have hright := M.localEndpointDiscrepancy_internal (M.overlay R) p spaces.2.1 C hR wR
  have hkernel : M.massProjectorInternal p (dR-dL)=0 := by
    rw [map_sub,show M.massProjectorInternal p dR=0 from hright.2.1,
      show M.massProjectorInternal p dL=0 from hleft.2.1,sub_self]
  have hdual := M.localPivot_reverseCFL_internal p h s Cr (sub_nonneg.mpr hab.le) hr hd (dR-dL) hkernel
  have deg (l) (hl : k<l) : E.coeff l=0 := by
    change W.coeff l-P (W.coeff l)=0
    rw [hW l hl,map_zero,sub_zero]
  have val (t) : PolynomialModule.eval t E=PolynomialModule.eval t W-P (PolynomialModule.eval t W) :=
    PolynomialModule.eval_map ℝ _ W t
  have hl : ‖dL‖≤C*‖PolynomialModule.eval a₀ E‖ := (hleft.2.2).trans_eq (congrArg (fun v => C*‖v‖) (val a₀).symm)
  have hright' : ‖dR‖≤C*‖PolynomialModule.eval b E‖ := (hright.2.2).trans_eq (congrArg (fun v => C*‖v‖) (val b).symm)
  have hend := endpoints_sq s C (((k:ℝ)+1)^2) _ _ _ _ _ (sub_nonneg.mpr hab.le)
    (norm_nonneg dL) (norm_nonneg dR) hl hright'
    (heatPolynomialModule_left_norm_sq_le_internal a₀ b hab k E deg)
    (heatPolynomialModule_endpoint_norm_sq_le_internal a₀ b hab k E deg)
  have hc : c=oneDimDirichletAffineCorrectionInternal a₀ b dL dR := by
    change (_+oneDimDirichletAffineCorrectionInternal a₀ b dL dR)-_=_
    abel
  rw [hc]
  exact (oneDimDirichletAffineCorrection_energy_internal a₀ b hab dL dR J B hdual).trans
    (mul_le_mul_of_nonneg_left hend (by positivity))

end SpaceTimeOptimality.Optimality
