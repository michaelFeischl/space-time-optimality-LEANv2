module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferGraphComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferSlabPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarsConnectedInternal

/-! The actual same-trace planar trial and its global parabolic graph
distance on the spatial realization, charged to the selected fine solution
and to the sum of the physical core prices. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

theorem planeNVBSpatialTransfer_graphPrice_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (k : ℕ) (hk : 1≤k)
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
      (∀ i l,k<l → (W i).coeff l=0) →
      (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        v ⟨t,ht⟩=PolynomialModule.eval t (W i)) →
      v ⟨0,le_rfl,T.property.le⟩∈planeNVBConformingFESubmoduleInternal p (S.spatial ⟨0,S.time.slabCount_pos⟩) →
      ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,∃ F : C(Icc (0:ℝ) T.val,V₂),
        F ⟨0,le_rfl,T.property.le⟩=v ⟨0,le_rfl,T.property.le⟩ ∧
        (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
          F ⟨t,ht⟩=PolynomialModule.eval t (S.localCorrectedPolynomialInternal p i (W i))) ∧
        (⇑(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from X.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
          fun t => F (projIcc 0 T.val T.property.le t)) ∧
        ‖heatAmbientGraphPointInternal n₂ Ω T X-heatAmbientGraphPointInternal n₂ Ω T w‖≤
          K*(‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)-
              (show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1)‖+
            Real.sqrt (∑ i,(planeNVBSearchCellForestPriceInternal I M j p x hx f S.time i (S.spatial i) : ℝ))) := by
  obtain ⟨A,hA,hprice⟩ := planeNVBSpatialTransfer_slabPrice_internal a p C hC (planeNVBLocalLipschitzStars_internal a) hve
  let D := planeNVBSpatialTransferEnergyConstantInternal k (planeNVBLocalPivotConstantInternal a p hsz*Cr.val) C
  have hD : 0<D := by
    dsimp only [D,planeNVBSpatialTransferEnergyConstantInternal]
    have := heatTemporalInverseSquaredConstantInternal_pos k
    positivity
  refine ⟨Real.sqrt D*A,mul_pos (Real.sqrt_pos.mpr hD) hA,?_⟩
  intro T I M j x hx f S gStar Cg hc hL hR hf w v hv W hW hpol hi
  have hd (i) (l : Fin (S.spatial i).val.leafNodes.length) := (S.spatial i).diam_le_of_slabFloor_internal gStar Cg Cr
    ⟨S.time.slabLength i,S.time.slabLength_pos i⟩ (hf i) _ (List.mem_map.mpr ⟨_,List.get_mem _ l,rfl⟩)
  obtain ⟨X,F,h₀,hF,hX,hgraph⟩ := S.localCorrectedGraphComparison_internal p k hk hsz C Cr.val Cr.property.le hL hR hd w v hv W hW hpol hi
  refine ⟨X,F,h₀,hF,hX,?_⟩
  have bound := Real.sqrt_le_sqrt hgraph
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hD.le] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left (hprice I M j x hx f S.time S.spatial hc w.val.1) (Real.sqrt_nonneg D)).trans_eq
    (mul_assoc _ _ _).symm)

end SpaceTimeOptimality.Optimality
