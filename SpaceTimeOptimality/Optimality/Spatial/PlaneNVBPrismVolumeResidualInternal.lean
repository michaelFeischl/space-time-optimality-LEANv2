module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismVolumeLaplacianInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous

/-! The physical volume residual on an actual planar NVB space-time prism,
using the selected projected Radau solution and its cellwise classical
coordinate Laplacian. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBPrismVolumeResidualInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, by decide⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (node : PlaneNVBNode r)
    (hnode : node ∈ (M i).val.leafNodes) :
    Lp (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior)) 2
      (volume.restrict (I.slab i)) := by
  let R := (M i).cellL2RestrictionInternal node hnode
  let V := spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
  have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let fI := ((Lp.memLp f).mono_measure hμ).toLp f
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  let dt := heatPolynomialModuleDerivativeInternal (P i)
  let d : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (I.slab i)) :=
    heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
      (I.cut_strictMono i.castSucc_lt_succ) dt
  exact R.compLp fI - (R.comp V).compLp d +
    planeNVBProjectedSlabCellLaplacianLpInternal I M j p x hx f i node hnode

theorem planeNVBPrismVolumeResidual_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, by decide⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (node : PlaneNVBNode r)
    (hnode : node ∈ (M i).val.leafNodes) :
    let R := (M i).cellL2RestrictionInternal node hnode
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    ∀ᵐ t ∂(volume.restrict (I.slab i)),
      planeNVBPrismVolumeResidualInternal I M j p x hx f i node hnode t =
        R (f t) - R (spatialH10ValueContinuousInternal
          ⟨2, Nat.zero_lt_succ 1⟩ Ω
          (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) +
          (M i).cellCoordinateLaplacianLp_internal p node hnode
            (PolynomialModule.eval t W) := by
  intro R P W
  let V := spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
  have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let hf := (Lp.memLp f).mono_measure hμ
  let fI := hf.toLp f
  let dt := heatPolynomialModuleDerivativeInternal (P i)
  let hm := heatPolynomialModule_eval_memLp_Ioc_internal dt _ _
    (I.cut_strictMono i.castSucc_lt_succ)
  let d : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (I.slab i)) := hm.toLp (fun t => PolynomialModule.eval t dt)
  let L := planeNVBProjectedSlabCellLaplacianLpInternal I M j p x hx f i node hnode
  filter_upwards [Lp.coeFn_add (R.compLp fI - (R.comp V).compLp d) L,
    Lp.coeFn_sub (R.compLp fI) ((R.comp V).compLp d),
    R.coeFn_compLp fI, (R.comp V).coeFn_compLp d,
    hf.coeFn_toLp, hm.coeFn_toLp,
    planeNVBProjectedSlabCellLaplacianLp_ae_internal I M j p x hx f i node hnode]
    with t hadd hsub hR hV hf' hd' hL
  change (R.compLp fI - (R.comp V).compLp d + L) t = _
  have hfa : fI t = f t := hf'
  have hda : d t = PolynomialModule.eval t dt := hd'
  change L t = _ at hL
  simpa only [Pi.add_apply, Pi.sub_apply, hsub, hR, hV, hfa, hda, hL,
    ContinuousLinearMap.comp_apply] using hadd

end SpaceTimeOptimality.Optimality
