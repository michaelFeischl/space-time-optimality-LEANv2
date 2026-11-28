module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchForestComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellOmittedSlabInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchGlobalPrice_le_comparison_residual_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (hxQ : x∈planeNVBConformingFESpace p (MQ ⟨0,Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let gF := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
    let gQ := planeNVBSearchCellFineGradientInternal Q MQ j p x hxQ f
    (∑ i : Fin Q.slabCount,
      (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q i (MQ i) : ℝ)) ≤
      ‖gF-gQ‖^2 +
      ∑ i : Fin Q.slabCount, ∑ l : Fin (MQ i).val.leafNodes.length,
        let m := (MQ i).val.leafNodes.get l
        volume.real (a.nodeTriangle m).triangle.closedInterior *
          ‖planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i m
            (List.get_mem _ l)‖^2 := by
  intro gF gQ
  have htμ (i : Fin Q.slabCount) :
      volume.restrict (Q.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal]
    exact heatTimeSlabMeasure_le_global_internal _ _ _
  have hrep (i : Fin Q.slabCount) :
      ⇑(gF-gQ) =ᵐ[volume.restrict (Q.slab i)] (fun t => gF t-gQ t) :=
    (Lp.coeFn_sub gF gQ).filter_mono (ae_mono (htμ i))
  have mass : (∑ i : Fin Q.slabCount,
      ∫ t, ‖gF t-gQ t‖^2 ∂volume.restrict (Q.slab i)) = ‖gF-gQ‖^2 := by
    have h := Q.sum_slab_energy_of_ae_internal (gF-gQ) (fun _ t => gF t-gQ t) hrep
    have slab (i : Fin Q.slabCount) :
        (∫ t in Q.cut i.castSucc..Q.cut i.succ, ‖gF t-gQ t‖^2) =
          ∫ t, ‖gF t-gQ t‖^2 ∂volume.restrict (Q.slab i) := by
      rw [intervalIntegral.integral_of_le (Q.cut_strictMono i.castSucc_lt_succ).le]
      rfl
    simpa only [slab] using h
  have residual (i : Fin Q.slabCount) (l : Fin (MQ i).val.leafNodes.length) :
      (∫ t, ‖planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i
        ((MQ i).val.leafNodes.get l) (List.get_mem _ l) t‖^2
          ∂volume.restrict (Q.slab i)) =
      ‖planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i
        ((MQ i).val.leafNodes.get l) (List.get_mem _ l)‖^2 := by
    rw [← real_inner_self_eq_norm_sq
      (planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i
        ((MQ i).val.leafNodes.get l) (List.get_mem _ l)), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∑ i : Fin Q.slabCount,
        ((∫ t, ‖gF t-gQ t‖^2 ∂volume.restrict (Q.slab i)) +
          ∑ l : Fin (MQ i).val.leafNodes.length,
            volume.real (a.nodeTriangle ((MQ i).val.leafNodes.get l)).triangle.closedInterior *
              ‖planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i
                ((MQ i).val.leafNodes.get l) (List.get_mem _ l)‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [residual] using
        planeNVBSearchForestPrice_le_comparison_residual_internal F MF Q MQ j p x hxF hxQ f i
    _ = _ := by rw [Finset.sum_add_distrib, mass]

theorem planeNVBSearchGlobalPrice_le_spatialIndicator_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (hxQ : x∈planeNVBConformingFESpace p (MQ ⟨0,Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let gF := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
    let gQ := planeNVBSearchCellFineGradientInternal Q MQ j p x hxQ f
    (∑ i : Fin Q.slabCount,
      (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q i (MQ i) : ℝ)) ≤
      ‖gF-gQ‖^2 +
      ∑ i : Fin Q.slabCount, ∑ l : Fin (MQ i).val.leafNodes.length,
        (planeNVBSpatialIndicatorSqInternal Q MQ j p x hxQ f i l : ℝ) := by
  intro gF gQ
  exact (planeNVBSearchGlobalPrice_le_comparison_residual_internal F MF Q MQ j p x hxF hxQ f).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
      planeNVBSearchCell_residual_le_indicator_internal Q MQ j p x hxQ f i l))

end SpaceTimeOptimality.Optimality
