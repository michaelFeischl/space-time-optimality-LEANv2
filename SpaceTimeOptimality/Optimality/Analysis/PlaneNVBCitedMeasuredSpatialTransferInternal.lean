module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferCorrectedTrialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferFullTrialPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedMeasuredGalerkinTransferInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRealizedComparisonInternal

/-! Measured spatial transfer to the actual three-neighbor comparison mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- The source spatial-transfer inequality for the computed estimator,
the continuous polynomial's genuine joint temporal error, and the physical
core search prices. The constant precedes the time horizon, meshes and data. -/
theorem planeNVBCited_measuredSpatialTransfer_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (C : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p k →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p k C Cg Cr →
    ∃ L : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (F : P.ComparisonMeshInternal k Cg Cr)
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (gStar : ℕ)
      (hI : P.time.IsEqualMSectionRefinement k S.time),
      (∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
        (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar)) →
      S.time.IsForwardGraded Cg →
      (∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
        (a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩) (S.spatial i)) →
      F.val.UsesMassProjectorStabilityInternal p C →
      S.neighborOverlayInternal.UsesMassProjectorStabilityInternal p C →
      (∀ i,(S.spatial i).localMassProjectorStableInternal p C.val) →
      (∀ i,((S.spatial (overlayPrevIndex i)).overlay (S.spatial i)).localMassProjectorStableInternal p C.val) →
      (∀ i,((S.spatial i).overlay (S.spatial (overlayNextIndex i))).localMassProjectorStableInternal p C.val) →
      ∀ (x : V₂) (hxF : x∈planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (hxS : x∈planeNVBConformingFESubmoduleInternal p (S.spatial ⟨0,S.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (w : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,V₂)),
      v ⟨0,le_rfl,T.property.le⟩=x →
      (⇑(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
        fun t => v (projIcc 0 T.val T.property.le t)) →
      ∀ (W : Fin S.time.slabCount → PolynomialModule ℝ V₂) (hW : ∀ i l,k.val<l → (W i).coeff l=0),
      (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        v ⟨t,ht⟩=PolynomialModule.eval t (W i)) →
      ∀ η : Fin S.time.slabCount → NNReal,
      (∀ i,IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω S.time j i (W i) f (η i)) →
      let U := S.neighborOverlayInternal
      let ηF := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      let D := Real.sqrt (‖heatAmbientGraphPointInternal n₂ Ω T w -
        planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hxF f‖^2 + ∑ i,(η i : ℝ))
      let price := ∑ i,(planeNVBSearchCellForestPriceInternal F.val.time F.val.spatial j p x hxF f S.time i (S.spatial i) : ℝ)
      ∃ hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩),
        U.measuredEstimatorInternal P.time j hI p x hxU f hf ≤ L.val*(ηF+D+Real.sqrt price) := by
  intro k rel best
  obtain ⟨K,trialBound⟩ := planeNVBSpatialTransfer_correctedTrialIndicator_internal a p j C Cg Cr hve sz
  obtain ⟨A,hA,graphBound⟩ := planeNVBSpatialTransfer_fullTrialGraphPrice_internal a p k C.val Cr C.property.le hve sz
  obtain ⟨B,transfer⟩ := planeNVBCited_measuredGalerkinTransfer_internal (a:=a) p j C Cg Cr rel best
  obtain ⟨R,hR⟩ := rel
  let c := Real.sqrt 2*R.val
  have hc : 0≤c := mul_nonneg (Real.sqrt_nonneg _) R.property.le
  let L := Real.sqrt K.val*(3+c)+B.val*(2+A)
  have hL : 0<L := add_pos (mul_pos (Real.sqrt_pos.mpr K.property) (by linarith only [hc]))
    (mul_pos B.property (by linarith only [hA]))
  refine ⟨⟨L,hL⟩,?_⟩
  intro T P F S gStar hI base grade floors sF sU hs hl hr x hxF hxS f hf w v hzero hv W hW hw η hη U ηF D price
  obtain ⟨⟨U₀,had⟩,he,_⟩ := P.exists_realizedComparison_internal S k Cg Cr gStar S.prismCount base hI grade floors le_rfl
  change U₀=U at he
  subst U₀
  let Q : P.ComparisonMeshInternal k Cg Cr := ⟨U,had⟩
  let i₀ : Fin S.time.slabCount := ⟨0,S.time.slabCount_pos⟩
  have hxU : x∈planeNVBConformingFESpace p (U.spatial i₀) := by
    have hx' : x∈planeNVBConformingFESpace p (S.spatial i₀) := by
      rw [←planeNVBConformingFESubmodule_coe_internal]
      exact hxS
    exact PlaneNVBMeshV2.feSpace_subset_of_history_internal (S.spatial i₀) (U.spatial i₀) p
      (S.core_refines_neighborOverlay_internal i₀) hx'
  refine ⟨hxU,?_⟩
  let G := heatAmbientGraphPointInternal n₂ Ω T
  let zF := planeNVBSelectedAmbientXInternal F.val.time F.val.spatial j p x hxF f
  let u := heatActualSolutionInternal n₂ Ω T x f
  let ds := ‖G w-G zF‖
  let E := ∑ i,(η i : ℝ)
  have hp : 0≤price := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hE : 0≤E := Finset.sum_nonneg fun i _ => (η i).property
  have hD : 0≤D := Real.sqrt_nonneg _
  have hηF : 0≤ηF := F.val.measuredEstimator_nonneg_internal P.time j _ p x hxF f hf
  have sqD : D^2=ds^2+E := Real.sq_sqrt (add_nonneg (sq_nonneg _) hE)
  have hds : ds≤D := (sq_le_sq₀ (norm_nonneg _) hD).mp ((le_add_of_nonneg_right hE).trans_eq sqD.symm)
  let total := ηF+D+Real.sqrt price
  have ht : 0≤total := add_nonneg (add_nonneg hηF hD) (Real.sqrt_nonneg _)
  have htF : ηF≤total := by dsimp only [total]; linarith only [hD,Real.sqrt_nonneg price]
  have htD : D≤total := by dsimp only [total]; linarith only [hηF,Real.sqrt_nonneg price]
  have htDP : ds+Real.sqrt price≤total := by dsimp only [total]; linarith only [hds,hηF]
  have hcoord := heatAmbientGraph_value_sq_le_internal n₂ Ω T (G w-G zF)
  have hval : ‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)-
      (show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from zF.val.1)‖≤ds :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hcoord
  obtain ⟨q,_,hlocal,htrace,hgraph⟩ := graphBound F.val.time F.val.spatial j x hxF f S gStar Cg hs hl hr floors
    w v hv W hW hw (hzero.symm ▸ hxS)
  let z := G (U.trialStageAmbientInternal p k q).2
  let full := ∑ i : Fin S.time.slabCount,(planeNVBFEFullSlabIndicatorSqInternal P.time S.time j hI U.spatial p i
    (U.trialStage_existsUnique_slabTrial_internal p k q i).choose f hf : ℝ)
  have hfull : full≤K.val*(E+‖G u-G w‖^2+ds^2+price) := by
    let corr (i : Fin S.time.slabCount) := (S.localCorrected_existsUnique_slabTrial_internal p k i (W i) (hW i)).choose
    let measure (i : Fin S.time.slabCount) (b : planeNVBSlabFETrialInternal S.time U.spatial p k i) :=
      (planeNVBFEFullSlabIndicatorSqInternal P.time S.time j hI U.spatial p i b f hf : ℝ)
    have identical : full=∑ i,measure i (corr i) := Finset.sum_congr rfl fun i _ => congrArg (measure i) (hlocal i)
    exact identical.le.trans (trialBound P.time F.val.time F.val.spatial x hxF f hf S gStar hI had.2 hs hl hr floors w v hv W hW hw η hη)
  have hg : ‖z-G w‖ ≤ A*total := hgraph.trans (mul_le_mul_of_nonneg_left ((add_le_add hval le_rfl).trans htDP) hA.le)
  have hrel : ‖G u-G zF‖ ≤ c*ηF := planeNVBCitedReliability_pooled_internal P p k Cg Cr R F x hxF f hf
    (hR C P Cg Cr F sF x hxF f hf)
  have hu : ‖G u-G w‖ ≤ (1+c)*total := calc
    _ ≤ ‖G u-G zF‖+‖G zF-G w‖ := by simpa only [dist_eq_norm] using dist_triangle (G u) (G zF) (G w)
    _ ≤ c*ηF+ds := by rw [norm_sub_rev (G zF)]; exact add_le_add hrel le_rfl
    _ ≤ c*total+total := add_le_add (mul_le_mul_of_nonneg_left htF hc) (hds.trans htD)
    _ = _ := by ring
  have hre : Real.sqrt price ≤ total := by dsimp only [total]; linarith only [hηF,hD]
  have hsquares : E+‖G u-G w‖^2+ds^2+price ≤ ((3+c)*total)^2 := by
    have a₁ := pow_le_pow_left₀ hD htD 2
    have a₂ := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have a₃ := pow_le_pow_left₀ (Real.sqrt_nonneg price) hre 2
    rw [Real.sq_sqrt hp] at a₃
    nlinarith only [a₁,a₂,a₃,sqD,mul_nonneg hc (sq_nonneg total),sq_nonneg total]
  have htrial : Real.sqrt full ≤ Real.sqrt K.val*((3+c)*total) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith only [hc]) ht),?_⟩
    rw [mul_pow,Real.sq_sqrt K.property.le]
    exact hfull.trans (mul_le_mul_of_nonneg_left hsquares K.property.le)
  have hfg : ‖G zF-z‖ ≤ (1+A)*total := calc
    _ ≤ ‖G zF-G w‖+‖G w-z‖ := by simpa only [dist_eq_norm] using dist_triangle (G zF) (G w) z
    _ ≤ total + A*total := by rw [norm_sub_rev (G zF),norm_sub_rev (G w) z]; exact add_le_add (hds.trans htD) hg
    _ = _ := by ring
  have hgF : ‖G zF-z‖+ηF ≤ (2+A)*total := (add_le_add hfg htF).trans_eq (by ring)
  have hz : z.snd=x.value.val := htrace.trans (congrArg (fun y : V₂ => y.value.val) hzero)
  have hmeas := transfer P F Q sF sU x hxF hxU f hf q hz
  change U.measuredEstimatorInternal P.time j hI p x hxU f hf ≤ Real.sqrt full+B.val*(‖G zF-z‖+ηF) at hmeas
  exact hmeas.trans ((add_le_add htrial (mul_le_mul_of_nonneg_left hgF B.property.le)).trans_eq (by dsimp only [L]; ring))

end SpaceTimeOptimality.Optimality
