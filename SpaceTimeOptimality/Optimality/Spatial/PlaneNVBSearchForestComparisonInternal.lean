module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellComparisonResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- The actual fine spatial price on one competitor slab is bounded with
constant one by the global two-solution gradient difference and the original
competitor volume residual, summed over its actual physical leaves. -/
theorem planeNVBSearchForestPrice_le_comparison_residual_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (F : TimePartition T) (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (Q : TimePartition T) (MQ : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hxF : x∈planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
    (hxQ : x∈planeNVBConformingFESpace p (MQ ⟨0,Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin Q.slabCount) :
    let gF := planeNVBSearchCellFineGradientInternal F MF j p x hxF f
    let gQ := planeNVBSearchCellFineGradientInternal Q MQ j p x hxQ f
    (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q i (MQ i) : ℝ) ≤
      (∫ t, ‖gF t-gQ t‖^2 ∂volume.restrict (Q.slab i)) +
      ∑ l : Fin (MQ i).val.leafNodes.length,
        let m := (MQ i).val.leafNodes.get l
        volume.real (a.nodeTriangle m).triangle.closedInterior *
          (∫ t, ‖planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i m
            (List.get_mem _ l) t‖^2 ∂volume.restrict (Q.slab i))
 := by
  intro gF gQ
  let node := fun l : Fin (MQ i).val.leafNodes.length => (MQ i).val.leafNodes.get l
  let R := fun l : Fin (MQ i).val.leafNodes.length =>
    planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal (node l)) NVBPlane
  let w := fun l : Fin (MQ i).val.leafNodes.length =>
    planeNVBPrismVolumeResidualInternal Q MQ j p x hxQ f i (node l) (List.get_mem _ l)
  have cell (l : Fin (MQ i).val.leafNodes.length) :
      (planeNVBSearchCellPriceInternal F MF j p x hxF f Q i (node l) : ℝ) ≤
        (∫ t, ‖R l (gF t-gQ t)‖^2 ∂volume.restrict (Q.slab i)) +
        volume.real (a.nodeTriangle (node l)).triangle.closedInterior *
          (∫ t, ‖w l t‖^2 ∂volume.restrict (Q.slab i)) := by
    have self (v : Lp ℝ 2 (volume.restrict (a.nodeTriangle (node l)).triangle.closedInterior)) :
        planeNVBSearchCellRestrictLpInternal
          (Measure.restrict_mono_set volume (Subset.rfl :
            (a.nodeTriangle (node l)).triangle.closedInterior ⊆
              (a.nodeTriangle (node l)).triangle.closedInterior)) ℝ v = v := by
      apply Lp.ext
      exact planeNVBSearchCellRestrictLp_ae_internal _ v
    simpa only [self] using
      (planeNVBSearchCellPrice_le_comparison_residual_internal F MF Q MQ j p x hxF hxQ f
        i (node l) (node l) (List.get_mem _ l) Subset.rfl)
  have htμ : volume.restrict (Q.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal]
    exact heatTimeSlabMeasure_le_global_internal _ _ _
  have integrable (l : Fin (MQ i).val.leafNodes.length) :
      Integrable (fun t => ‖R l (gF t-gQ t)‖^2) (volume.restrict (Q.slab i)) :=
    ((R l).comp_memLp' (((Lp.memLp gF).sub (Lp.memLp gQ)).mono_measure htμ)).integrable_norm_pow
      (p:=2) (by decide)
  have mass : (∑ l : Fin (MQ i).val.leafNodes.length,
      ∫ t, ‖R l (gF t-gQ t)‖^2 ∂volume.restrict (Q.slab i)) =
      ∫ t, ‖gF t-gQ t‖^2 ∂volume.restrict (Q.slab i) := by
    rw [← integral_finsetSum Finset.univ (fun l _ => integrable l)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change (∑ l : Fin (MQ i).val.leafNodes.length, ‖R l (gF t-gQ t)‖^2) = _
      exact (MQ i).vectorMassPartition_internal (gF t-gQ t)
  have price : (planeNVBSearchCellForestPriceInternal F MF j p x hxF f Q i (MQ i) : ℝ) =
      ∑ l : Fin (MQ i).val.leafNodes.length,
        (planeNVBSearchCellPriceInternal F MF j p x hxF f Q i (node l) : ℝ) := by
    unfold planeNVBSearchCellForestPriceInternal
    exact NNReal.coe_sum Finset.univ _
  calc
    _ ≤ ∑ l : Fin (MQ i).val.leafNodes.length,
        ((∫ t, ‖R l (gF t-gQ t)‖^2 ∂volume.restrict (Q.slab i)) +
          volume.real (a.nodeTriangle (node l)).triangle.closedInterior *
            (∫ t, ‖w l t‖^2 ∂volume.restrict (Q.slab i))) :=
      price.trans_le (Finset.sum_le_sum fun l _ => cell l)
    _ = _ := by rw [Finset.sum_add_distrib, mass]

end SpaceTimeOptimality.Optimality
