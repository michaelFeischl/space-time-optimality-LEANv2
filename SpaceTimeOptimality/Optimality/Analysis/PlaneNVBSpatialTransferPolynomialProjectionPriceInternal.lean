module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBContinuousPolynomialSlabGraphErrorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferSlabPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarsConnectedInternal

/-! The summed projection price for the same polynomial used by the realized slab estimators. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem slab_projection_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (hab : a<b) (P : V →L[ℝ] V) (W : PolynomialModule ℝ V) (z : ℝ → V)
    (hz : z =ᵐ[volume.restrict (Ioc a b)] fun t => PolynomialModule.eval t W) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab
      (PolynomialModule.map ℝ (ContinuousLinearMap.id ℝ V-P).toLinearMap W)‖^2 =
      ∫ t in Ioc a b,‖z t-P (z t)‖^2 := by
  rw [oneDimDirichletPolynomial_evalLp_sq_internal,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [ht]
  exact congrArg (fun v : V => ‖v‖^2) (PolynomialModule.eval_map ℝ
    (ContinuousLinearMap.id ℝ V-P).toLinearMap W t)

/-- The squared projection errors of a continuous piecewise polynomial are
controlled by its value distance from the fine solution and the original spatial prices. -/
theorem planeNVBSpatialTransfer_polynomialProjectionPrice_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (C : ℝ) (hC : 0≤C) (hve : PlaneNVBLocalVeeserFamilyInternal a p) :
    ∃ L : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (j : ℕ)
      (x : V₂) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      (∀ i,(S.spatial i).localMassProjectorStableInternal p C) →
      ∀ (w : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,V₂)),
      (⇑(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
        fun t => v (projIcc 0 T.val T.property.le t)) →
      ∀ W : Fin S.time.slabCount → PolynomialModule ℝ V₂,
      (∀ i t,t∈Icc (S.time.cut i.castSucc) (S.time.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
        v ⟨t,ht⟩=PolynomialModule.eval t (W i)) →
      let E := fun i => PolynomialModule.map ℝ
        (ContinuousLinearMap.id ℝ _-(S.spatial i).localAmbientMassProjectorInternal p).toLinearMap (W i)
      (∑ i,‖heatPolynomialModule_evalLp_Ioc_internal _ _ (S.time.cut_strictMono i.castSucc_lt_succ) (E i)‖^2) ≤
        L.val*(‖(show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from w.val.1)-
          (show Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) from (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1)‖^2+
          ∑ i,(planeNVBSearchCellForestPriceInternal I M j p x hx f S.time i (S.spatial i) : ℝ)) := by
  obtain ⟨A,hA,bound⟩ := planeNVBSpatialTransfer_slabPrice_internal a p C hC (planeNVBLocalLipschitzStars_internal a) hve
  refine ⟨⟨2*A^2,by positivity⟩,?_⟩
  intro T I M j x hx f S hs w v hv W hw E
  let z : Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) := w.val.1
  let zF : Lp V₂ 2 (volume.restrict (Ioo 0 T.val)) := (planeNVBSelectedAmbientXInternal I M j p x hx f).val.1
  let price := ∑ i,(planeNVBSearchCellForestPriceInternal I M j p x hx f S.time i (S.spatial i) : ℝ)
  let proj := ∑ i,‖heatPolynomialModule_evalLp_Ioc_internal _ _ (S.time.cut_strictMono i.castSucc_lt_succ) (E i)‖^2
  have hrep := (planeNVB_continuousPolynomial_slabGraphError_internal S.time w v hv W hw).1
  have hp : 0≤price := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have he : 0≤proj := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have eq : proj = ∑ i,∫ t in S.time.slab i,‖z t-((S.spatial i).massProjectorInternal p (z t)).val‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact slab_projection_sq _ _ (S.time.cut_strictMono i.castSucc_lt_succ)
      ((S.spatial i).localAmbientMassProjectorInternal p) (W i) z (hrep i)
  have hbound : Real.sqrt proj ≤ A*(‖z-zF‖+Real.sqrt price) := by
    rw [eq]
    exact bound I M j x hx f S.time S.spatial hs z
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg proj) hbound 2
  rw [Real.sq_sqrt he,mul_pow] at hsq
  have hsum : (‖z-zF‖+Real.sqrt price)^2 ≤ 2*(‖z-zF‖^2+price) := by
    nlinarith only [sq_nonneg (‖z-zF‖-Real.sqrt price),Real.sq_sqrt hp]
  exact hsq.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg A)).trans_eq (by ring))

end SpaceTimeOptimality.Optimality
