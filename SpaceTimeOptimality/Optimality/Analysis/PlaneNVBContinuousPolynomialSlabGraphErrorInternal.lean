module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal

/-! Slab graph errors seen by a continuous polynomial representative of a physical ambient field. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem slab_error_sum {T : {t : ℝ // 0<t}} (I : TimePartition T)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : Lp H 2 (volume.restrict (Ioo 0 T.val))) (f : Fin I.slabCount → ℝ → H)
    (hf : ∀ i, ⇑v =ᵐ[volume.restrict (I.slab i)] f i) :
    (∀ i, IntegrableOn (fun t => ‖u t-f i t‖^2) (I.slab i) volume) ∧
    (∑ i, ∫ t in I.slab i, ‖u t-f i t‖^2) = ‖u-v‖^2 := by
  have hμ i : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have he i : ⇑(u-v) =ᵐ[volume.restrict (I.slab i)] fun t => u t-f i t := by
    filter_upwards [(Lp.coeFn_sub u v).filter_mono (ae_mono (hμ i)),hf i] with t ht hv
    exact ht.trans (congrArg (u t - ·) hv)
  refine ⟨fun i => ((memLp_congr_ae (he i)).mp ((Lp.memLp (u-v)).mono_measure (hμ i))).integrable_norm_pow
    (p:=2) (by decide),?_⟩
  refine Eq.trans ?_ (I.sum_slab_energy_of_ae_internal (u-v) _ he)
  apply Finset.sum_congr rfl
  intro i _
  exact (intervalIntegral.integral_of_le (f:=fun t => ‖u t-f i t‖^2) (I.cut_strictMono i.castSucc_lt_succ).le).symm

/-- A continuous polynomial representative determines both physical coordinates.
Their total slab error against any ambient field is bounded by the graph distance. -/
theorem planeNVB_continuousPolynomial_slabGraphError_internal
    {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (X : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,SpatialH10 n₂ Ω))
    (hv : (⇑(show Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.1)
      =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => v (projIcc 0 T.val T.property.le t)))
    (W : Fin I.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω))
    (hW : ∀ i t,t ∈ Icc (I.cut i.castSucc) (I.cut i.succ) → ∀ ht : t ∈ Icc 0 T.val,
      v ⟨t,ht⟩ = PolynomialModule.eval t (W i)) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let z : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := X.val.1
    let dz : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := X.val.2.val.2
    (∀ i, ⇑z =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (W i)) ∧
    (∀ i, ⇑dz =ᵐ[volume.restrict (I.slab i)] fun t =>
      J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))) ∧
    ∀ u : HeatAmbientXFTCIntersection n₂ Ω T,
      let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
      let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
      (∑ i : Fin I.slabCount, ∫ t in I.slab i,
        ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))‖^2 +
        ‖y t-PolynomialModule.eval t (W i)‖^2) ≤
        ‖heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T X‖^2 := by
  intro J z dz
  letI : InnerProductSpace ℝ (SpatialH10Dual n₂ Ω) := spatialH10DualRieszInnerInternal _ _
  obtain ⟨Y,hY,hD,_⟩ := planeNVBSpatialTransfer_ambientCoordinates_internal I v W hW
  have hval : Y.val.1 = X.val.1 := Lp.ext (hY.trans hv.symm)
  have eq : Y=X := by
    apply Subtype.ext
    exact Prod.ext hval (heatAmbientXFTCIntersection_pair_unique_internal n₂ Ω T Y.val.1 Y.val.2 X.val.2
      Y.property (X.property.trans (congrArg (heatTimePivotLpInternal n₂ Ω T) hval.symm)))
  rw [eq] at hD
  have hZ (i : Fin I.slabCount) : ⇑z =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (W i) := by
    have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    filter_upwards [hv.filter_mono (ae_mono hμ),ae_restrict_mem (μ:=volume)
      (measurableSet_Ioc (a:=I.cut i.castSucc) (b:=I.cut i.succ))] with t ht hs
    have hmem : t ∈ Icc 0 T.val :=
      ⟨by rw [← I.cut_zero]; exact (I.cut_strictMono.monotone (Fin.zero_le _)).trans hs.1.le,
       by rw [← I.cut_last]; exact hs.2.trans (I.cut_strictMono.monotone (Fin.le_last _))⟩
    change z t=v (projIcc 0 T.val T.property.le t) at ht
    rw [projIcc_of_mem _ hmem] at ht
    exact ht.trans (hW i t ⟨hs.1.le,hs.2⟩ hmem)
  refine ⟨hZ,hD,?_⟩
  intro u y dy
  obtain ⟨hzInt,hzSum⟩ := slab_error_sum I y z _ hZ
  obtain ⟨hdInt,hdSum⟩ := slab_error_sum I dy dz _ hD
  calc
    _ = ‖dy-dz‖^2 + ‖y-z‖^2 := by
      rw [← hdSum,← hzSum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => integral_add (hdInt i) (hzInt i))
    _ ≤ _ := by
      rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)

end SpaceTimeOptimality.Optimality
