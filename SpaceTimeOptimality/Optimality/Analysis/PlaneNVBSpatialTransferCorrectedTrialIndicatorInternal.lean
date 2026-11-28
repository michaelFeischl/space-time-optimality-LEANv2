module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCorrectedSlabIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferPolynomialProjectionPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalGraphPerturbationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal

/-! The global estimator of the corrected comparison on the physical three-neighbor mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- Summing the actual corrected finite-element indicators costs a uniform
multiple of the physical graph errors, the temporal indicators and the core prices. -/
theorem planeNVBSpatialTransfer_correctedTrialIndicator_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (j : ℕ) (C : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ L : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}} (I₀ F : TimePartition T)
      (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (x : V₂) (hx : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f)
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (gStar : ℕ)
      (hI : I₀.IsEqualMSectionRefinement k S.time),
      S.neighborOverlayInternal.IsAdmissibleInternal Cg Cr →
      (∀ i,(S.spatial i).localMassProjectorStableInternal p C.val) →
      (∀ i,((S.spatial (overlayPrevIndex i)).overlay (S.spatial i)).localMassProjectorStableInternal p C.val) →
      (∀ i,((S.spatial i).overlay (S.spatial (overlayNextIndex i))).localMassProjectorStableInternal p C.val) →
      (∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
        (a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩) (S.spatial i)) →
      ∀ (w : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,V₂)),
      (⇑(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
        fun t => v (projIcc 0 T.val T.property.le t)) →
      ∀ (W : Fin S.time.slabCount → PolynomialModule ℝ V₂) (hW : ∀ i l,k.val<l → (W i).coeff l=0),
      (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        v ⟨t,ht⟩=PolynomialModule.eval t (W i)) →
      ∀ η : Fin S.time.slabCount → NNReal,
      (∀ i,IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω S.time j i (W i) f (η i)) →
      let U := S.neighborOverlayInternal
      let Q := fun i => (S.localCorrected_existsUnique_slabTrial_internal p k i (W i) (hW i)).choose
      let G := heatAmbientGraphPointInternal n₂ Ω T
      (∑ i,(planeNVBFEFullSlabIndicatorSqInternal I₀ S.time j hI U.spatial p i (Q i) f hf : ℝ)) ≤ L.val*
        ((∑ i,(η i : ℝ)) + ‖G (heatActualSolutionInternal n₂ Ω T x f)-G w‖^2 +
          ‖G w-planeNVBSelectedGraphPointInternal F MF j p x hx f‖^2 +
          ∑ i,(planeNVBSearchCellForestPriceInternal F MF j p x hx f S.time i (S.spatial i) : ℝ)) := by
  intro k
  obtain ⟨K,localBound⟩ := planeNVBSpatialTransfer_correctedSlabIndicator_internal (a:=a) p j C.val Cg Cr sz
  obtain ⟨A,projection⟩ := planeNVBSpatialTransfer_polynomialProjectionPrice_internal a p C.val C.property.le hve
  refine ⟨⟨K.val*(1+A.val),mul_pos K.property (by linarith only [A.property])⟩,?_⟩
  intro T I₀ F MF x hx f hf S gStar hI hadm hc hL hR hflo w v hv W hW hw η hη U Q G
  let u := heatActualSolutionInternal n₂ Ω T x f
  let zF := planeNVBSelectedAmbientXInternal F MF j p x hx f
  let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
  let err i := ∫ t in S.time.slab i,
    ‖(show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from u.val.2.val.2) t-
      J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))‖^2 +
    ‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from u.val.1) t-PolynomialModule.eval t (W i)‖^2
  let price i := (planeNVBSearchCellForestPriceInternal F MF j p x hx f S.time i (S.spatial i) : ℝ)
  let E i := PolynomialModule.map ℝ (ContinuousLinearMap.id ℝ _-(S.spatial i).localAmbientMassProjectorInternal p).toLinearMap (W i)
  let proj (i : Fin S.time.slabCount) := ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (S.time.cut_strictMono i.castSucc_lt_succ) (E i)‖^2
  let full (i : Fin S.time.slabCount) := (planeNVBFEFullSlabIndicatorSqInternal I₀ S.time j hI U.spatial p i (Q i) f hf : ℝ)
  have diam (i) (l : Fin (S.spatial i).val.leafNodes.length) := (S.spatial i).diam_le_of_slabFloor_internal gStar Cg Cr
    ⟨S.time.slabLength i,S.time.slabLength_pos i⟩ (hflo i) _ (List.mem_map.mpr ⟨_,List.get_mem _ l,rfl⟩)
  have loc (i) : full i ≤ K.val*((η i:ℝ)+err i+price i+proj i) :=
    localBound I₀ F MF x hx S hI i f hf (W i) (hW i) (η i) (hη i) hadm (hL i) (hR i) (diam i)
  have hErr : (∑ i,err i)≤‖G u-G w‖^2 :=
    (planeNVB_continuousPolynomial_slabGraphError_internal S.time w v hv W hw).2.2 u
  have coord : ‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1) -
      (show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from zF.val.1)‖^2 ≤ ‖G w-G zF‖^2 := by
    have h := heatAmbientGraph_value_sq_le_internal n₂ Ω T (G w-G zF)
    exact h
  have hProj : (∑ i,proj i) ≤ A.val*(‖G w-G zF‖^2+∑ i,price i) :=
    (projection F MF j x hx f S hc w v hv W hw).trans (mul_le_mul_of_nonneg_left (add_le_add coord le_rfl) A.property.le)
  let total := (∑ i,(η i : ℝ))+‖G u-G w‖^2+‖G w-G zF‖^2+∑ i,price i
  have h1 : (∑ i,(η i : ℝ))+‖G u-G w‖^2+∑ i,price i ≤ total := by
    dsimp only [total]
    linarith only [sq_nonneg ‖G w-G zF‖]
  have he₀ : 0≤∑ i,(η i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (η i)
  have h2 : ‖G w-G zF‖^2+∑ i,price i ≤ total := by
    dsimp only [total]
    linarith only [he₀,sq_nonneg ‖G u-G w‖]
  change (∑ i, full i) ≤ (K.val*(1+A.val))*total
  calc
    _ ≤ ∑ i,K.val*((η i:ℝ)+err i+price i+proj i) := Finset.sum_le_sum fun i _ => loc i
    _ = K.val*((∑ i,(η i:ℝ))+(∑ i,err i)+(∑ i,price i)+∑ i,proj i) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ K.val*(total+A.val*total) := mul_le_mul_of_nonneg_left (add_le_add
      ((add_le_add (add_le_add le_rfl hErr) le_rfl).trans h1)
      (hProj.trans (mul_le_mul_of_nonneg_left h2 A.property.le))) K.property.le
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
