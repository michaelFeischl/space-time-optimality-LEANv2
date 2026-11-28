module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedRealizedSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialAmbientTemporalIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedSlabGraphErrorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferCorrectionEnergyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSlabEstimatorPerturbation

/-! The original-load estimator of the corrected finite-element comparison on one realized time slab. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

private theorem square_perturb {a b e c : ℝ} (ha : 0≤a) (hb : 0≤b) (he : 0≤e)
    (h : |Real.sqrt a-Real.sqrt b| ≤ c*Real.sqrt e) : a ≤ 2*b+2*c^2*e := by
  have le : Real.sqrt a ≤ Real.sqrt b+c*Real.sqrt e := by linarith only [(le_abs_self _).trans h]
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) le 2
  nlinarith only [sq,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt he,sq_nonneg (Real.sqrt b-c*Real.sqrt e),
    congrArg (c^2 * ·) (Real.sq_sqrt he)]


/-- On the three-neighbor mesh the corrected slab indicator is paid for by
the temporal comparison indicator, its local error against the weak solution,
the spatial price and the core projection error. -/
theorem planeNVBSpatialTransfer_correctedSlabIndicator_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (Cstb : ℝ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ K : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}} (I₀ F : TimePartition T)
      (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (hI : I₀.IsEqualMSectionRefinement k S.time) (i : Fin S.time.slabCount)
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f)
      (W : PolynomialModule ℝ (SpatialH10 n₂ Ω)) (hW : ∀ m,k.val<m → W.coeff m=0)
      (η : NNReal) (_ : IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω S.time j i W f η),
      let U := S.neighborOverlayInternal
      let M := S.spatial i
      U.IsAdmissibleInternal Cg Cr →
      ((S.spatial (overlayPrevIndex i)).overlay M).localMassProjectorStableInternal p Cstb →
      (M.overlay (S.spatial (overlayNextIndex i))).localMassProjectorStableInternal p Cstb →
      (∀ l : Fin M.val.leafNodes.length, Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior^2 ≤
        Cr.val*S.time.slabLength i) →
      let Q := (S.localCorrected_existsUnique_slabTrial_internal p k i W hW).choose
      let u := heatActualSolutionInternal n₂ Ω T x f
      let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
      let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
      let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
      let E := PolynomialModule.map ℝ (ContinuousLinearMap.id ℝ _-M.localAmbientMassProjectorInternal p).toLinearMap W
      let price := (planeNVBSearchCellForestPriceInternal F MF j p x hx f S.time i M : ℝ)
      (planeNVBFEFullSlabIndicatorSqInternal I₀ S.time j hI U.spatial p i Q f hf : ℝ) ≤ K.val *
        ((η : ℝ) + (∫ t in S.time.slab i, ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))‖^2 +
          ‖y t-PolynomialModule.eval t W‖^2) + price +
          ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (S.time.cut_strictMono i.castSucc_lt_succ) E‖^2) := by
  intro k
  obtain ⟨A,hA,spatial⟩ := planeNVBProjected_realizedSpatialIndicator_price_internal (a:=a) p
  obtain ⟨C,hC,perturb⟩ := planeNVB_slab_estimator_perturbation a p j Cg Cr
  let d := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
  let b := planeNVBLocalPivotConstantInternal a p sz*Cr.val
  let N := b^2*heatTemporalInverseSquaredConstantInternal k.val
  let H := (2*(1+b^2))*(2*Cstb^2*((k.val:ℝ)+1)^2)
  have hN : 0≤N := mul_nonneg (sq_nonneg _) (heatTemporalInverseSquaredConstantInternal_pos _).le
  have hH : 0≤H := by dsimp only [H]; positivity
  let K := 4 + 6*A + 4*d^2 + 4*A*(1+N) + 2*C^2*H
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨⟨K,hK⟩,?_⟩
  intro T I₀ F MF x hx S hI i f hf W hW η hη U M hadm hL hR diam Q u J y dy E price
  let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
  let P := M.localAmbientMassProjectorInternal p
  let PW := PolynomialModule.map ℝ P.toLinearMap W
  let l := S.time.cut i.castSucc
  let r₁ := S.time.cut i.succ
  let hab := S.time.cut_strictMono i.castSucc_lt_succ
  let proj := ‖heatPolynomialModule_evalLp_Ioc_internal l r₁ hab E‖^2
  let err := ∫ t in S.time.slab i, ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))‖^2 +
    ‖y t-PolynomialModule.eval t W‖^2
  let errB := ∫ t in S.time.slab i, ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val‖^2 +
    ‖y t-(PolynomialModule.eval t B).val‖^2
  obtain ⟨q,hq,hspace⟩ := spatial F MF j x hx S i W hW f
  let inc := (planeNVBConformingFESubmoduleInternal p (U.spatial i)).subtype
  have qamb : PolynomialModule.map ℝ inc q.val = PW := by
    rw [hq]
    apply PolynomialModule.coeff_injective
    ext n
    rfl
  have EQ : W-PW=E := by
    apply PolynomialModule.coeff_injective
    ext n
    rfl
  have time := planeNVBFETimeIndicator_le_ambientPolynomial_internal I₀ S.time j hI U.spatial p i q W hW f hf η hη
  change _ ≤ 2*(η : ℝ)+2*d^2*‖heatPolynomialModule_evalLp_Ioc_internal l r₁ hab
    (W-PolynomialModule.map ℝ inc q.val)‖^2 at time
  rw [qamb,EQ] at time
  change _ ≤ A*(errB+price) at hspace
  have herr : errB ≤ 2*err+2*(1+N)*proj := planeNVBSpatialTransfer_projectedSlabError_internal S.time i p k.val sz Cr M diam W hW u
  have qcorr : PolynomialModule.map ℝ inc Q.val = S.localCorrectedPolynomialInternal p i W :=
    (S.localCorrected_existsUnique_slabTrial_internal p k i W hW).choose_spec.1
  let corr := S.localCorrectedPolynomialInternal p i W-PW
  have corrEq : PolynomialModule.map ℝ inc (Q-q).val = corr := by
    change PolynomialModule.map ℝ inc (Q.val-q.val) = _
    rw [map_sub,qcorr,qamb]
  have hcorr : oneDimDirichletPolynomialEnergyInternal l r₁ J corr ≤ H*proj := by
    have energy := planeNVBSpatialTransfer_correction_energy_internal p sz Cstb Cr.val Cr.property.le
      (S.spatial (overlayPrevIndex i)) M (S.spatial (overlayNextIndex i)) hL hR l r₁ hab diam k.val W hW
    exact energy.trans_eq (mul_assoc _ _ _).symm
  let full := fun q => (planeNVBFEFullSlabIndicatorSqInternal I₀ S.time j hI U.spatial p i q f hf : ℝ)
  have hpert := perturb I₀ U hadm hI i Q q f hf
  change |Real.sqrt (full Q)-Real.sqrt (full q)| ≤ C*Real.sqrt
    (oneDimDirichletPolynomialEnergyInternal l r₁ J (PolynomialModule.map ℝ inc (Q-q).val)) at hpert
  rw [corrEq] at hpert
  have hpos : 0 ≤ oneDimDirichletPolynomialEnergyInternal l r₁ J corr := add_nonneg
    (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _))
  have hs := square_perturb (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hpos hpert
  have hb : full q ≤ (2*(η : ℝ)+2*d^2*proj)+A*((2*err+2*(1+N)*proj)+price) :=
    (add_le_add time hspace).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add herr le_rfl) hA.le))
  have sum := hs.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (mul_le_mul_of_nonneg_left hcorr (by positivity)))
  let tot := (η : ℝ)+err+price+proj
  have he : 0 ≤ err := integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : 0 ≤ price := NNReal.coe_nonneg _
  have hz : 0 ≤ proj := sq_nonneg _
  have hη0 : 0≤(η : ℝ) := NNReal.coe_nonneg η
  have bounds : (η : ℝ)≤tot ∧ err≤tot ∧ price≤tot ∧ proj≤tot := by
    dsimp only [tot]
    exact ⟨by linarith only [he,hp,hz],by linarith only [hη0,hp,hz],by linarith only [hη0,he,hz],
      by linarith only [hη0,he,hp]⟩
  change full Q ≤ K*tot
  calc
    _ ≤ 4*(η:ℝ)+4*d^2*proj+4*A*err+4*A*(1+N)*proj+2*A*price+2*C^2*H*proj := sum.trans_eq (by ring)
    _ ≤ 4*tot+4*d^2*tot+4*A*tot+4*A*(1+N)*tot+2*A*tot+2*C^2*H*tot := by
      gcongr <;> first | positivity | exact bounds.1 | exact bounds.2.1 | exact bounds.2.2.1 | exact bounds.2.2.2
    _ = _ := by dsimp only [K]; ring

end SpaceTimeOptimality.Optimality
