module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFacetJumpTime

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellResidualTime

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous

/-! Literal Bochner L² cell residuals and directed face jumps for any
actual planar finite-element temporal polynomial and the original load. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBFEFacetJumpTime_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (i : Fin I.slabCount) (e : M.directedFacetIndexInternal) :
    (planeNVBFEFacetJumpTimeInternal I M p B i e : ℝ →
      Lp ℝ 2 ((μH[1]).restrict
        ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior))
      =ᵐ[volume.restrict (I.slab i)]
        (fun s => M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
          (PolynomialModule.eval s B)) := by
  let J := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let P := PolynomialModule.map ℝ J.toLinearMap B
  have h := (heatPolynomialModule_eval_memLp_Ioc_internal P
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  change (planeNVBFEFacetJumpTimeInternal I M p B i e : ℝ → _) =ᵐ[
    volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ))] _
  exact h.trans (.of_forall fun s => PolynomialModule.eval_map ℝ J.toLinearMap B s)

theorem planeNVBFECellResidualTime_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    let D := heatPolynomialModuleDerivativeInternal B
    (planeNVBFECellResidualTimeInternal I M p B f i n : ℝ →
      Lp ℝ 2 (volume.restrict
        (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior))
      =ᵐ[volume.restrict (I.slab i)] (fun s =>
        M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
          (PolynomialModule.eval s D).val.value.val) := by
  intro D
  let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
  let S := planeNVBConformingFESubmoduleInternal p M
  let V := spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
  let Dp := PolynomialModule.map ℝ (((R.comp V).comp S.subtypeL).toLinearMap) D
  let Lap := PolynomialModule.map ℝ
    (M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n)
      (List.get_mem _ n)) B
  have hμ : volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)) ≤
      volume.restrict (Ioo 0 T.val) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let hf := (Lp.memLp f).mono_measure hμ
  let fI := hf.toLp f
  let dLp := heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) Dp
  let lLp := heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) Lap
  let ff := R.compLp fI
  filter_upwards [Lp.coeFn_add (ff - dLp) lLp, Lp.coeFn_sub ff dLp,
    R.coeFn_compLp fI, hf.coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal Dp
      (I.cut i.castSucc) (I.cut i.succ)
      (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal Lap
      (I.cut i.castSucc) (I.cut i.succ)
      (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp]
    with s hadd hsub hR hF hD hL
  change (ff - dLp + lLp) s = _
  change fI s = f s at hF
  change dLp s = PolynomialModule.eval s Dp at hD
  change lLp s = PolynomialModule.eval s Lap at hL
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hR, hF, hD, hL]
  have hDp : PolynomialModule.eval s Dp =
      ((R.comp V).comp S.subtypeL) (PolynomialModule.eval s D) :=
    PolynomialModule.eval_map ℝ (((R.comp V).comp S.subtypeL).toLinearMap) D s
  have hLap : PolynomialModule.eval s Lap =
      M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n)
        (List.get_mem _ n) (PolynomialModule.eval s B) :=
    PolynomialModule.eval_map ℝ
      (M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n)
        (List.get_mem _ n)) B s
  rw [hDp, hLap]
  change R (f s) - R (V (PolynomialModule.eval s D).val) +
    M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n)
      (List.get_mem _ n) (PolynomialModule.eval s B) = _
  have hV : V (PolynomialModule.eval s D).val =
      (PolynomialModule.eval s D).val.value.val := by
    change spatialH10ValueLinear ⟨2, Nat.zero_lt_succ 1⟩ Ω
      (PolynomialModule.eval s D).val = _
    exact spatialH10ValueLinear_apply ..
  rw [hV]
  rfl

/-- Specializing to the true spatial mass projection recovers the earlier
projected residual field with identical Bochner meaning. -/
theorem planeNVBFECellResidualTime_projected_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    planeNVBFECellResidualTimeInternal I M p
      (PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W) f i n =
      planeNVBProjectedCellResidualTimeInternal I M p W f i n := by
  rfl

/-- The corresponding directed face field agrees with the earlier projected
jump on every genuine interior incidence. -/
theorem planeNVBFEFacetJumpTime_projected_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (W : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (i : Fin I.slabCount) (e : M.directedFacetIndexInternal) :
    planeNVBFEFacetJumpTimeInternal I M p
      (PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W) i e =
      planeNVBProjectedFacetJumpTimeInternal I M p W i e := by
  rfl

end SpaceTimeOptimality.Optimality
