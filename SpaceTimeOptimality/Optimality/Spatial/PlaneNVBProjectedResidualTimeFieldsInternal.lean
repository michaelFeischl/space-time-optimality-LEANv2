module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedResidualEfficiencyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous

/-! Actual Bochner time L² classes for projected planar cell residuals,
cell load oscillations, and directed face jumps. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBProjectedCellResidualTimeInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    Lp (Lp ℝ 2 (volume.restrict
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)) 2
      (volume.restrict (I.slab i)) := by
  let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
  let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
  let S := planeNVBConformingFESubmoduleInternal p M
  let V := spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
  let Dp := PolynomialModule.map ℝ (((R.comp V).comp S.subtypeL).toLinearMap)
    (heatPolynomialModuleDerivativeInternal B)
  let Lap := PolynomialModule.map ℝ
    (M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n)
      (List.get_mem _ n)) B
  have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hμ' : volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)) ≤
      volume.restrict (Ioo 0 T.val) := by
    simpa only [TimePartition.slab] using hμ
  let fI := ((Lp.memLp f).mono_measure hμ').toLp f
  change Lp (Lp ℝ 2 (volume.restrict
    (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)) 2
      (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)))
  exact R.compLp fI -
    heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
      (I.cut_strictMono i.castSucc_lt_succ) Dp +
    heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
      (I.cut_strictMono i.castSucc_lt_succ) Lap

noncomputable def planeNVBProjectedCellOscillationTimeInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    Lp (Lp ℝ 2 (volume.restrict
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)) 2
      (volume.restrict (I.slab i)) := by
  let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
  let P := (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
  have hμ : volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)) ≤
      volume.restrict (Ioo 0 T.val) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let fI := ((Lp.memLp f).mono_measure hμ).toLp f
  change Lp (Lp ℝ 2 (volume.restrict
    (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)) 2
      (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)))
  exact R.compLp fI - (P.comp R).compLp fI

noncomputable def planeNVBProjectedFacetJumpTimeInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (i : Fin I.slabCount) (e : M.directedFacetIndexInternal) :
    Lp (Lp ℝ 2 ((μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior)) 2
      (volume.restrict (I.slab i)) := by
  let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
  let J := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let P := PolynomialModule.map ℝ J.toLinearMap B
  change Lp (Lp ℝ 2 ((μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior)) 2
      (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)))
  exact heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) P

theorem planeNVBProjectedFacetJumpTime_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (i : Fin I.slabCount) (e : M.directedFacetIndexInternal) :
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    (planeNVBProjectedFacetJumpTimeInternal I M p W i e : ℝ →
      Lp ℝ 2 ((μH[1]).restrict
        ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior))
      =ᵐ[volume.restrict (I.slab i)]
        (fun s => M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
          (PolynomialModule.eval s B)) := by
  intro B
  let J := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let P := PolynomialModule.map ℝ J.toLinearMap B
  have h := (heatPolynomialModule_eval_memLp_Ioc_internal P
    (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  change (planeNVBProjectedFacetJumpTimeInternal I M p W i e : ℝ → _) =ᵐ[
    volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ))] _
  exact h.trans (.of_forall fun s => PolynomialModule.eval_map ℝ J.toLinearMap B s)

theorem planeNVBProjectedCellOscillationTime_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
    let P := (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
    (planeNVBProjectedCellOscillationTimeInternal I M p f i n : ℝ →
      Lp ℝ 2 (volume.restrict
        (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior))
      =ᵐ[volume.restrict (I.slab i)] (fun s => R (f s) - P (R (f s))) := by
  intro R P
  have hμ : volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)) ≤
      volume.restrict (Ioo 0 T.val) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let hf := (Lp.memLp f).mono_measure hμ
  let fI := hf.toLp f
  filter_upwards [Lp.coeFn_sub (R.compLp fI) ((P.comp R).compLp fI),
    R.coeFn_compLp fI, (P.comp R).coeFn_compLp fI, hf.coeFn_toLp] with s hs hR hPR hf'
  change (R.compLp fI - (P.comp R).compLp fI) s = _
  change fI s = f s at hf'
  simpa only [hs, Pi.sub_apply, hR, hPR, hf', ContinuousLinearMap.comp_apply]

theorem planeNVBProjectedCellResidualTime_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let D := heatPolynomialModuleDerivativeInternal B
    (planeNVBProjectedCellResidualTimeInternal I M p W f i n : ℝ →
      Lp ℝ 2 (volume.restrict
        (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior))
      =ᵐ[volume.restrict (I.slab i)] (fun s =>
        M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
          (PolynomialModule.eval s D).val.value.val) := by
  intro B D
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

end SpaceTimeOptimality.Optimality
