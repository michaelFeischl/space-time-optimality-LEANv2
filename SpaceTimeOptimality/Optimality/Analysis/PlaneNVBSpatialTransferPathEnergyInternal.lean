module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferCorrectionEnergyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferCoreDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferGluedTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal

/-! The physical derivative and spatial energy of the corrected planar
path difference are controlled by the summed core projection errors. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

noncomputable def planeNVBSpatialTransferEnergyConstantInternal (k : ℕ) (B C : ℝ) : ℝ :=
  2*((2*(1+B^2))*(2*C^2*((k:ℝ)+1)^2)+(1+B^2*heatTemporalInverseSquaredConstantInternal k))

theorem PlaneNVBSpaceTimeMeshV2.localCorrectedPathEnergy_internal
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (k : ℕ)
    (hsz : PlaneNVBLocalScottZhangFamilyInternal a p) (C Cr : ℝ) (hr : 0≤Cr)
    (hL : ∀ i,((M.spatial (overlayPrevIndex i)).overlay (M.spatial i)).localMassProjectorStableInternal p C)
    (hR : ∀ i,((M.spatial i).overlay (M.spatial (overlayNextIndex i))).localMassProjectorStableInternal p C)
    (hd : ∀ i (l : Fin (M.spatial i).val.leafNodes.length),
      Metric.diam (a.nodeTriangle ((M.spatial i).val.leafNodes.get l)).triangle.closedInterior^2≤Cr*M.time.slabLength i)
    (W : Fin M.time.slabCount → PolynomialModule ℝ V₂) (hW : ∀ i l,k<l → (W i).coeff l=0) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let B := planeNVBLocalPivotConstantInternal a p hsz*Cr
    let E := fun i => PolynomialModule.map ℝ
      (ContinuousLinearMap.id ℝ _-(M.spatial i).localAmbientMassProjectorInternal p).toLinearMap (W i)
    (∑ i,oneDimDirichletPolynomialEnergyInternal (M.time.cut i.castSucc) (M.time.cut i.succ) J
      (M.localCorrectedPolynomialInternal p i (W i)-W i))≤planeNVBSpatialTransferEnergyConstantInternal k B C*
        ∑ i,‖heatPolynomialModule_evalLp_Ioc_internal _ _ (M.time.cut_strictMono i.castSucc_lt_succ) (E i)‖^2 := by
  letI : InnerProductSpace ℝ (SpatialH10Dual n₂ Ω) := spatialH10DualRieszInnerInternal _ _
  intro J B E
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let l := M.time.cut i.castSucc
  let r₁ := M.time.cut i.succ
  have hab : l<r₁ := M.time.cut_strictMono i.castSucc_lt_succ
  let P := (M.spatial i).localAmbientMassProjectorInternal p
  let Q := M.localCorrectedPolynomialInternal p i (W i)
  let c := Q-PolynomialModule.map ℝ P.toLinearMap (W i)
  let Z := ‖heatPolynomialModule_evalLp_Ioc_internal l r₁ hab (E i)‖^2
  let A := 2*(1+B^2)*(2*C^2*((k:ℝ)+1)^2)
  let N := B^2*heatTemporalInverseSquaredConstantInternal k
  have hcor : oneDimDirichletPolynomialEnergyInternal l r₁ J c≤A*Z := by
    have lead := planeNVBSpatialTransfer_correction_energy_internal p hsz C Cr hr (M.spatial (overlayPrevIndex i))
      (M.spatial i) (M.spatial (overlayNextIndex i)) (hL i) (hR i) l r₁ hab (hd i) k (W i) (hW i)
    exact lead.trans_eq (mul_assoc _ _ Z).symm
  have hbulk : oneDimDirichletPolynomialEnergyInternal l r₁ J (E i)≤(1+N)*Z := by
    unfold oneDimDirichletPolynomialEnergyInternal
    have hsum := congrArg₂ (·+·) (oneDimDirichletPolynomial_evalLp_sq_internal l r₁ hab (E i))
      (oneDimDirichletPolynomial_compLp_sq_internal l r₁ hab J (heatPolynomialModuleDerivativeInternal (E i)))
    apply hsum.symm.le.trans
    have hd' := planeNVBSpatialTransfer_coreDerivative_internal p hsz Cr hr (M.spatial i) l r₁ hab (hd i) k (W i) (hW i)
    exact (add_le_add (le_refl Z) hd').trans_eq (by change Z+N*Z=(1+N)*Z; ring)
  have he (t : ℝ) : PolynomialModule.eval t (Q-W i)=PolynomialModule.eval t c-PolynomialModule.eval t (E i) := by
    rw [map_sub,show PolynomialModule.eval t c=_ from map_sub (PolynomialModule.eval t) Q _,
      show PolynomialModule.eval t (PolynomialModule.map ℝ P.toLinearMap (W i))=_ from PolynomialModule.eval_map ℝ _ _ t,
      show PolynomialModule.eval t (E i)=_ from PolynomialModule.eval_map ℝ _ _ t]
    change _=_-P (PolynomialModule.eval t (W i))-(PolynomialModule.eval t (W i)-P (PolynomialModule.eval t (W i)))
    abel
  exact (oneDimDirichletPolynomialEnergy_sub_le_internal l r₁ hab J c (E i) (Q-W i) he).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hcor hbulk) (by norm_num : (0:ℝ)≤2)).trans_eq
      (by change 2*(A*Z+(1+N)*Z)=2*(A+(1+N))*Z; ring))

end SpaceTimeOptimality.Optimality
