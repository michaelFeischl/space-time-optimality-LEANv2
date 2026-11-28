module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal

/-! Same-load differences of actual FE residuals are their zero-load residuals. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem derivative_eval_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B D : PolynomialModule ℝ E) (s : ℝ) :
    PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal (B-D)) =
      PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B) -
      PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal D) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (B-D) s).unique
  simpa only [map_sub,Pi.sub_def] using
    (heatPolynomialModule_hasDerivAt_eval_internal B s).sub
      (heatPolynomialModule_hasDerivAt_eval_internal D s)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q})
    (B D : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (i : Fin I.slabCount)

/-- The affine cell residual difference cancels exactly the original common
load, leaving the zero-load residual of the actual FE polynomial difference. -/
theorem planeNVBFECellResidualTime_sub_internal
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin M.val.leafNodes.length) :
    planeNVBFECellResidualTimeInternal I M p B f i n -
      planeNVBFECellResidualTimeInternal I M p D f i n =
      planeNVBFECellResidualTimeInternal I M p (B-D) 0 i n := by
  let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
  let S := planeNVBConformingFESubmoduleInternal p M
  let V := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  let J := (R.comp V).comp S.subtypeL
  let L := M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get n) (List.get_mem _ n)
  have hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hz := (ae_mono hμ) (Lp.coeFn_zero (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
    (volume.restrict (Ioo 0 T.val)))
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (planeNVBFECellResidualTimeInternal I M p B f i n)
      (planeNVBFECellResidualTimeInternal I M p D f i n),
    planeNVBFECellResidualTime_ae_internal I M p B f i n,
    planeNVBFECellResidualTime_ae_internal I M p D f i n,
    planeNVBFECellResidualTime_ae_internal I M p (B-D) 0 i n,hz] with s hs hB hD hBD hzero
  rw [hs,Pi.sub_apply,hB,hD,hBD]
  change (R (f s) - J (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)) +
      L (PolynomialModule.eval s B)) -
    (R (f s) - J (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal D)) +
      L (PolynomialModule.eval s D)) =
    R ((0 : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) s) -
      J (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal (B-D))) +
      L (PolynomialModule.eval s (B-D))
  change (0 : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
    (volume.restrict (Ioo 0 T.val))) s = 0 at hzero
  simp only [hzero,map_zero,derivative_eval_sub,map_sub]
  abel

/-- Actual directed flux jumps are linear in the FE temporal polynomial. -/
theorem planeNVBFEFacetJumpTime_sub_internal (e : M.directedFacetIndexInternal) :
    planeNVBFEFacetJumpTimeInternal I M p B i e -
      planeNVBFEFacetJumpTimeInternal I M p D i e =
      planeNVBFEFacetJumpTimeInternal I M p (B-D) i e := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (planeNVBFEFacetJumpTimeInternal I M p B i e)
      (planeNVBFEFacetJumpTimeInternal I M p D i e),
    planeNVBFEFacetJumpTime_ae_internal I M p B i e,
    planeNVBFEFacetJumpTime_ae_internal I M p D i e,
    planeNVBFEFacetJumpTime_ae_internal I M p (B-D) i e] with s hs hB hD hBD
  simp only [hs,Pi.sub_apply,hB,hD,hBD,map_sub]

end SpaceTimeOptimality.Optimality
