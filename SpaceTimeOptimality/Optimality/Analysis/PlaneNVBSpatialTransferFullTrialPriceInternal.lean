module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferGraphPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBContinuousPolynomialSlabGraphErrorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal

/-! The corrected three-neighbor comparison as an actual full conforming trial. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- The corrected polynomial is a full trial on the realized mesh. Its trace and
graph estimate belong to that same trial, and each of its slab restrictions
is the unique corrected finite-element polynomial. -/
theorem planeNVBSpatialTransfer_fullTrialGraphPrice_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (C : ℝ) (Cr : {c : ℝ // 0<c}) (hC : 0≤C)
    (hve : PlaneNVBLocalVeeserFamilyInternal a p)
    (hsz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ K : ℝ,0<K ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (j : ℕ)
      (x : V₂) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (gStar : ℕ) (Cg : {c : ℝ // 1≤c}),
      (∀ i,(S.spatial i).localMassProjectorStableInternal p C) →
      (∀ i,((S.spatial (overlayPrevIndex i)).overlay (S.spatial i)).localMassProjectorStableInternal p C) →
      (∀ i,((S.spatial i).overlay (S.spatial (overlayNextIndex i))).localMassProjectorStableInternal p C) →
      (∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
        (a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩) (S.spatial i)) →
      ∀ (w : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,V₂)),
      (⇑(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
        fun t => v (projIcc 0 T.val T.property.le t)) →
      ∀ W : Fin S.time.slabCount → PolynomialModule ℝ V₂,
      ∀ (hW : ∀ i l,k.val<l → (W i).coeff l=0),
      (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        v ⟨t,ht⟩=PolynomialModule.eval t (W i)) →
      v ⟨0,le_rfl,T.property.le⟩∈planeNVBConformingFESubmoduleInternal p (S.spatial ⟨0,S.time.slabCount_pos⟩) →
      let U := S.neighborOverlayInternal
      ∃ q : U.trialStageInternal p k,
        (∀ i, q.val i = S.localCorrectedPolynomialInternal p i (W i)) ∧
        (∀ i, (U.trialStage_existsUnique_slabTrial_internal p k q i).choose =
          (S.localCorrected_existsUnique_slabTrial_internal p k i (W i) (hW i)).choose) ∧
        (heatAmbientGraphPointInternal n₂ Ω T (U.trialStageAmbientInternal p k q).2).snd =
          (v ⟨0,le_rfl,T.property.le⟩).value.val ∧
        ‖heatAmbientGraphPointInternal n₂ Ω T (U.trialStageAmbientInternal p k q).2-
          heatAmbientGraphPointInternal n₂ Ω T w‖ ≤
          K*(‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)-
              (show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1)‖+
            Real.sqrt (∑ i,(planeNVBSearchCellForestPriceInternal I M j p x hx f S.time i (S.spatial i) : ℝ))) := by
  obtain ⟨K,hK,go⟩ := planeNVBSpatialTransfer_graphPrice_internal a p k.val (by omega) C Cr hC hve hsz
  refine ⟨K,hK,?_⟩
  intro T I M j x hx f S gStar Cg hc hL hR hfloor w v hv W hW hw hinit U
  obtain ⟨X,F,hF₀,hF,hX,herr⟩ := go I M j x hx f S gStar Cg hc hL hR hfloor w v hv W hW hw hinit
  let P := fun i => S.localCorrectedPolynomialInternal p i (W i)
  let qloc i := (S.localCorrected_existsUnique_slabTrial_internal p k i (W i) (hW i)).choose
  let V i := planeNVBConformingFESubmoduleInternal p (U.spatial i)
  have hm i : PolynomialModule.map ℝ (V i).subtype (qloc i).val = P i :=
    (S.localCorrected_existsUnique_slabTrial_internal p k i (W i) (hW i)).choose_spec.1
  have ev i t : PolynomialModule.eval t (P i) = (PolynomialModule.eval t (qloc i).val).val := by
    rw [← hm i]
    exact PolynomialModule.eval_map ℝ (V i).subtype (qloc i).val t
  have mem : P ∈ U.trialStageInternal p k := by
    apply (U.mem_trialStageInternal_iff p k P).mpr
    refine ⟨?_,fun i t _ => (ev i t).symm ▸ (PolynomialModule.eval t (qloc i).val).property,?_,?_⟩
    · intro i m hr
      rw [← hm i]
      change (V i).subtype ((qloc i).val.coeff m)=0
      rw [(qloc i).property.1 m hr,map_zero]
    · intro i
      exact (ev i (U.time.cut i.succ)).symm ▸ (qloc i).property.2
    · intro i l hil
      have hc' (s : Fin (S.time.slabCount+1)) : S.time.cut s ∈ Icc (0:ℝ) T.val :=
        ⟨by rw [← S.time.cut_zero]; exact S.time.cut_strictMono.monotone (Fin.zero_le _),
         by rw [← S.time.cut_last]; exact S.time.cut_strictMono.monotone (Fin.le_last _)⟩
      have hi' := hF i _ ⟨(S.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩ (hc' i.succ)
      have hl' := hF l _ ⟨le_rfl,(S.time.cut_strictMono l.castSucc_lt_succ).le⟩ (hc' l.castSucc)
      exact hi'.symm.trans ((congrArg F (Subtype.ext (congrArg S.time.cut hil))).trans hl')
  let q : U.trialStageInternal p k := ⟨P,mem⟩
  have hdz := (planeNVB_continuousPolynomial_slabGraphError_internal S.time X F hX P hF).2.1
  have pair : (F,X)=U.trialStageAmbientInternal p k q :=
    (U.trialStageAmbient_iff p k q (F,X)).mp ⟨hF,hX,hdz⟩
  refine ⟨q,fun _ => rfl,?_,?_,?_⟩
  · intro i
    exact (U.trialStage_existsUnique_slabTrial_internal p k q i).unique
      (U.trialStage_existsUnique_slabTrial_internal p k q i).choose_spec.1 (hm i)
  · rw [← pair]
    exact (heatAmbient_trace_of_continuous_value_internal n₂ Ω T X F hX).trans (congrArg (fun z : V₂ => z.value.val) hF₀)
  · rw [← pair]
    exact herr

end SpaceTimeOptimality.Optimality
