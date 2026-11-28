module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferEndpointTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointPathInternal

/-! The physical endpoint-corrected trial on the entire planar
three-neighbor realization, with its resolved trace and reduced outgoing traces. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "V₂" => SpatialH10 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω

noncomputable def PlaneNVBSpaceTimeMeshV2.localCorrectedPolynomialInternal
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q}) (i : Fin M.time.slabCount)
    (W : PolynomialModule ℝ V₂) : PolynomialModule ℝ V₂ :=
  planeNVBSpatialTransferEndpointTrialInternal (M.spatial (overlayPrevIndex i)) (M.spatial i)
    (M.spatial (overlayNextIndex i)) p (M.time.cut i.castSucc) (M.time.cut i.succ) W

theorem PlaneNVBSpaceTimeMeshV2.localCorrectedTrial_internal
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1≤q})
    (k : ℕ) (hk : 1≤k) (W : Fin M.time.slabCount → PolynomialModule ℝ V₂)
    (hW : ∀ i j,k<j → (W i).coeff j=0)
    (hj : ∀ i l : Fin M.time.slabCount,i.succ=l.castSucc →
      PolynomialModule.eval (M.time.cut i.succ) (W i)=PolynomialModule.eval (M.time.cut l.castSucc) (W l))
    (u₀ : V₂) (hi₀ : PolynomialModule.eval 0 (W ⟨0,M.time.slabCount_pos⟩)=u₀)
    (hfe : u₀∈planeNVBConformingFESubmoduleInternal p (M.spatial ⟨0,M.time.slabCount_pos⟩)) :
    let P := fun i => M.localCorrectedPolynomialInternal p i (W i)
    let U := M.neighborOverlayInternal
    (∀ i j,k<j → (P i).coeff j=0) ∧
      (∀ i t,PolynomialModule.eval t (P i)∈planeNVBConformingFESubmoduleInternal p (U.spatial i)) ∧
      (∀ i,PolynomialModule.eval (M.time.cut i.succ) (P i)∈
        planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal M.time U.spatial i)) ∧
      (∀ i,¬i.val+1<M.time.slabCount → PolynomialModule.eval (M.time.cut i.succ) (P i)=
        (M.spatial i).localAmbientMassProjectorInternal p (PolynomialModule.eval (M.time.cut i.succ) (W i))) ∧
      ∃ F : C(Icc (0:ℝ) T.val,V₂), F ⟨0,le_rfl,T.property.le⟩=u₀ ∧
        ∀ i t,t∈Icc (M.time.cut i.castSucc) (M.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
          F ⟨t,ht⟩=PolynomialModule.eval t (P i) := by
  intro P U
  have spec i := planeNVBSpatialTransferEndpointTrial_spec_internal (M.spatial (overlayPrevIndex i))
    (M.spatial i) (M.spatial (overlayNextIndex i)) p (M.time.cut i.castSucc) (M.time.cut i.succ)
    (M.time.cut_strictMono i.castSucc_lt_succ) k hk (W i) (hW i)
  have hl (i) : PolynomialModule.eval (M.time.cut i.castSucc) (P i)=
      ((M.spatial (overlayPrevIndex i)).overlay (M.spatial i)).localAmbientMassProjectorInternal p
        (PolynomialModule.eval (M.time.cut i.castSucc) (W i)) := (spec i).2.2.1
  have hr (i) : PolynomialModule.eval (M.time.cut i.succ) (P i)=
      ((M.spatial i).overlay (M.spatial (overlayNextIndex i))).localAmbientMassProjectorInternal p
        (PolynomialModule.eval (M.time.cut i.succ) (W i)) := (spec i).2.2.2
  refine ⟨fun i => (spec i).1,fun i => (spec i).2.1,?_,?_,?_⟩
  · intro i
    rw [hr]
    exact M.localRightPair_reducedFE_internal p i
      ((((M.spatial i).overlay (M.spatial (overlayNextIndex i))).massProjectorInternal p _).property)
  · intro i hi
    have he : (M.spatial i).overlay (M.spatial i)=M.spatial i :=
      ((PlaneNVBMeshV2.overlay_characterization _ _ _).mpr (fun z => by simp)).symm
    rw [hr,planeNVBLocal_lastEndpointIndex_internal i hi,he]
  · let v (i : Fin M.time.slabCount) : C(Icc (M.time.cut i.castSucc) (M.time.cut i.succ),V₂) :=
      ⟨fun t => PolynomialModule.eval t.val (P i),(heatTemporalPolynomial_eval_continuous_internal (P i)).comp continuous_subtype_val⟩
    have match₂ i l (h : i.succ=l.castSucc) (h₁ h₂) : v i ⟨M.time.cut i.succ,h₁⟩=v l ⟨M.time.cut l.castSucc,h₂⟩ := by
      change PolynomialModule.eval (M.time.cut i.succ) (P i)=PolynomialModule.eval (M.time.cut l.castSucc) (P l)
      obtain ⟨hn,hp⟩ := planeNVBLocal_endpointIndices_internal i l h
      rw [hr,hl,hn,hp,hj i l h]
    obtain ⟨F,hF,_⟩ := M.time.existsUnique_continuousMap_of_closedSlab_agree v match₂
    refine ⟨F,?_,hF⟩
    let i : Fin M.time.slabCount := ⟨0,M.time.slabCount_pos⟩
    have hzero : M.time.cut i.castSucc=0 := M.time.cut_zero
    have hright : 0≤M.time.cut i.succ := hzero ▸ (M.time.cut_strictMono i.castSucc_lt_succ).le
    have h₀ : F ⟨0,le_rfl,T.property.le⟩=PolynomialModule.eval 0 (P i) := hF i 0 ⟨hzero.le,hright⟩ _
    rw [h₀,← hzero,hl,hzero,hi₀]
    let L := (M.spatial (overlayPrevIndex i)).overlay (M.spatial i)
    have hu : u₀∈planeNVBConformingFESubmoduleInternal p L :=
      ((M.spatial (overlayPrevIndex i)).localOverlayFESubmodule_internal (M.spatial i) p).2 hfe
    exact congrArg Subtype.val (L.localMassProjector_fixes_internal p ⟨u₀,hu⟩)

end SpaceTimeOptimality.Optimality
