module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferPathEnergyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal

/-! A single same-trace corrected trial in the true planar parabolic
graph, with its global graph distance bounded by the core projection error. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

theorem PlaneNVBSpaceTimeMeshV2.localCorrectedGraphComparison_internal
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (k : ℕ) (hk : 1≤k)
    (hsz : PlaneNVBLocalScottZhangFamilyInternal a p) (C Cr : ℝ) (hr : 0≤Cr)
    (hL : ∀ i,((M.spatial (overlayPrevIndex i)).overlay (M.spatial i)).localMassProjectorStableInternal p C)
    (hR : ∀ i,((M.spatial i).overlay (M.spatial (overlayNextIndex i))).localMassProjectorStableInternal p C)
    (hd : ∀ i (l : Fin (M.spatial i).val.leafNodes.length),
      Metric.diam (a.nodeTriangle ((M.spatial i).val.leafNodes.get l)).triangle.closedInterior^2≤Cr*M.time.slabLength i)
    (w : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,V₂))
    (hv : ⇑(show Lp V₂ 2 μT from w.val.1)=ᵐ[μT] fun t => v (projIcc 0 T.val T.property.le t))
    (W : Fin M.time.slabCount → PolynomialModule ℝ V₂) (hW : ∀ i l,k<l → (W i).coeff l=0)
    (hpol : ∀ i t,t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ) → ∀ hT : t∈Icc 0 T.val,
      v ⟨t,hT⟩=PolynomialModule.eval t (W i))
    (hi : v ⟨0,le_rfl,T.property.le⟩∈planeNVBConformingFESubmoduleInternal p (M.spatial ⟨0,M.time.slabCount_pos⟩)) :
    let P := fun i => M.localCorrectedPolynomialInternal p i (W i)
    let B := planeNVBLocalPivotConstantInternal a p hsz*Cr
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,∃ F : C(Icc (0:ℝ) T.val,V₂),
      F ⟨0,le_rfl,T.property.le⟩=v ⟨0,le_rfl,T.property.le⟩ ∧
      (∀ i t,t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,F ⟨t,ht⟩=PolynomialModule.eval t (P i)) ∧
      (⇑(show Lp V₂ 2 μT from X.val.1)=ᵐ[μT] fun t => F (projIcc 0 T.val T.property.le t)) ∧
      ‖heatAmbientGraphPointInternal n₂ Ω T X-heatAmbientGraphPointInternal n₂ Ω T w‖^2≤
        planeNVBSpatialTransferEnergyConstantInternal k B C*∑ i,∫ t in M.time.slab i,
          ‖(show Lp V₂ 2 μT from w.val.1) t-((M.spatial i).massProjectorInternal p ((show Lp V₂ 2 μT from w.val.1) t)).val‖^2 := by
  intro P B
  have hcut (j : Fin (M.time.slabCount+1)) : M.time.cut j∈Icc 0 T.val := by
    constructor
    · rw [← M.time.cut_zero]
      exact M.time.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← M.time.cut_last]
      exact M.time.cut_strictMono.monotone (Fin.le_last _)
  have hjoin (i l : Fin M.time.slabCount) (h : i.succ=l.castSucc) :
      PolynomialModule.eval (M.time.cut i.succ) (W i)=PolynomialModule.eval (M.time.cut l.castSucc) (W l) := by
    rw [← hpol i _ ⟨(M.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩ (hcut _),
      ← hpol l _ ⟨le_rfl,(M.time.cut_strictMono l.castSucc_lt_succ).le⟩ (hcut _)]
    exact congrArg v (Subtype.ext (congrArg M.time.cut h))
  let i₀ : Fin M.time.slabCount := ⟨0,M.time.slabCount_pos⟩
  have hz : M.time.cut i₀.castSucc=0 := M.time.cut_zero
  have hinit := (hpol i₀ 0 ⟨hz.le,(hcut i₀.succ).1⟩ ⟨le_rfl,T.property.le⟩).symm
  obtain ⟨_,_,_,_,F,hF₀,hF⟩ := M.localCorrectedTrial_internal p k hk W hW hjoin _ hinit hi
  obtain ⟨X,hX,_,_⟩ := planeNVBSpatialTransfer_ambientCoordinates_internal M.time F P hF
  refine ⟨X,F,hF₀,hF,hX,?_⟩
  let R := fun i => P i-W i
  have hdiffPolynomial (i t) (ht : t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ)) (hT : t∈Icc 0 T.val) :
      (F-v) ⟨t,hT⟩=PolynomialModule.eval t (R i) := by
    change F _-v _=PolynomialModule.eval t (_-_)
    rw [map_sub,hF i t ht hT,hpol i t ht hT]
  obtain ⟨Z,hZ,_,henergy⟩ := planeNVBSpatialTransfer_ambientCoordinates_internal M.time (F-v) R hdiffPolynomial
  have hdiff : Z.val.1=X.val.1-w.val.1 := by
    apply Lp.ext
    filter_upwards [hZ,hX,hv,Lp.coeFn_sub (show Lp V₂ 2 μT from X.val.1) (show Lp V₂ 2 μT from w.val.1)] with t hz hx hw he
    exact hz.trans ((congrArg₂ (·-·) hx.symm hw.symm).trans he.symm)
  have hz₀ : (F-v) ⟨0,le_rfl,T.property.le⟩=0 := sub_eq_zero.mpr hF₀
  rw [heatAmbientGraphPoint_dist_sq_internal n₂ Ω T X w Z hdiff,henergy,hz₀]
  have h0 : (0 : V₂).value.val=0 := map_zero (spatialH10ValueContinuousInternal n₂ Ω)
  rw [h0,norm_zero,zero_pow (by decide : 2≠0),add_zero]
  apply (M.localCorrectedPathEnergy_internal p k hsz C Cr hr hL hR hd W hW).trans_eq
  apply congrArg (planeNVBSpatialTransferEnergyConstantInternal k B C*·)
  apply Finset.sum_congr rfl
  intro i _
  let P₀ := (M.spatial i).localAmbientMassProjectorInternal p
  let E := PolynomialModule.map ℝ (ContinuousLinearMap.id ℝ _-P₀).toLinearMap (W i)
  have hab := M.time.cut_strictMono i.castSucc_lt_succ
  rw [oneDimDirichletPolynomial_evalLp_sq_internal _ _ hab,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  have hm : volume.restrict (M.time.slab i)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T M.time i]
    exact heatTimeSlabMeasure_le_global_internal T M.time i
  filter_upwards [hv.filter_mono (ae_mono hm),ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc (a:=M.time.cut i.castSucc) (b:=M.time.cut i.succ))] with t hv' ht
  have hT : t∈Icc 0 T.val := ⟨(hcut i.castSucc).1.trans ht.1.le,ht.2.trans (hcut i.succ).2⟩
  have he : (show Lp V₂ 2 μT from w.val.1) t=PolynomialModule.eval t (W i) := by
    rw [hv',projIcc_of_mem _ hT,hpol i t ⟨ht.1.le,ht.2⟩ hT]
  rw [he]
  exact congrArg (fun z : V₂ => ‖z‖^2) (PolynomialModule.eval_map ℝ (ContinuousLinearMap.id ℝ V₂-P₀).toLinearMap (W i) t)

end SpaceTimeOptimality.Optimality
