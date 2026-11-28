module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAlternateGalerkinInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingProjectedLoadInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatProjectedLoadShiftCancellationInternal

/-! The dual load in the actual planar alternate equation is precisely the
physical time projection of the original global H load under the pivot. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatPivot_global_restrict_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0 < t}) (I : TimePartition T)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount)
    (hlo : 0 ≤ I.cut i.castSucc) (hhi : I.cut i.succ ≤ T.val) :
    let J := spatialGelfandPivotCLMInternal n Ω
    heatSubintervalL2RestrictInternal hlo hhi (J.compLp f) =
      J.compLp (heatRestrictLoadToSlab n Ω T I f i) := by
  intro J
  let g := heatRestrictLoadToSlab n Ω T I f i
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hlo hhi))
  apply Lp.ext
  filter_upwards [heatSubintervalL2RestrictInternal_ae hlo hhi (J.compLp f),
    (J.coeFn_compLp f).filter_mono hμ, J.coeFn_compLp g,
    heatRestrictLoadToSlab_ae n Ω T I f i] with t hr hf hg he
  exact hr.trans (hf.trans ((congrArg J he.symm).trans hg.symm))

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- Exact projection identity for the uniquely characterized actual global
dual load; no polynomial-reproduction or projection premise is assumed. -/
theorem planeNVBSelectedAlternateLoad_projection_internal
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d}) (x : V₂)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (i : Fin I.slabCount)
    (hlo : 0 ≤ I.cut i.castSucc) (hhi : I.cut i.succ ≤ T.val) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
    let J := spatialGelfandPivotCLMInternal n₂ Ω
    let d := (planeNVBSelectedAlternateGalerkin_internal I M j p x hx f).choose
    heatSubintervalL2RestrictInternal hlo hhi d =
      heatHilbertSlabPolynomialProjection_internal (j + 2) (I.cut i.castSucc)
        (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
        (J.compLp (heatRestrictLoadToSlab n₂ Ω T I f i)) := by
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro J d
  have hd := (planeNVBSelectedAlternateGalerkin_internal I M j p x hx f).choose_spec.1.1 i
  have hproj := (heatTemporalProjectLoadOnSlab_dual_test_internal n₂ Ω T I (j + 2) f i).2.1
  have hμ := ae_mono (Measure.restrict_mono_set volume
    (show Ioo (I.cut i.castSucc) (I.cut i.succ) ⊆ I.slab i from Ioo_subset_Ioc_self))
  apply Lp.ext
  filter_upwards [heatSubintervalL2RestrictInternal_ae hlo hhi d,
    hd.filter_mono hμ, hproj] with t hr he hp
  exact hr.trans (he.trans ((PolynomialModule.eval_map ℝ J.toLinearMap
    (heatTemporalProjectLoadOnSlab n₂ Ω T I (j + 2) f i).val t).symm.trans hp.symm))

end SpaceTimeOptimality.Optimality
