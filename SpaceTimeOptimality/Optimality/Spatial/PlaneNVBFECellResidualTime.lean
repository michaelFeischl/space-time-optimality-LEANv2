module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2Restriction
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellCoordinateLaplacian
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivative
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous

/-! The physical Bochner L² cell residual of an actual finite-element
time polynomial, with its original load and genuine time derivative. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBFECellResidualTimeInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length) :
    Lp (Lp ℝ 2 (volume.restrict
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)) 2
      (volume.restrict (I.slab i)) := by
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

end SpaceTimeOptimality.Optimality
