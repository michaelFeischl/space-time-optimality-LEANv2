module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal

/-! The true coarse FE residual on a physical time slab restricts to the
same trial's actual fine-cell Bochner residual. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def PlaneNVBMeshV2.coreFEInclusion_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1 ≤ q}) :
    planeNVBConformingFESubmoduleInternal p M →ₗ[ℝ]
      planeNVBConformingFESubmoduleInternal p N :=
  Submodule.inclusion (by
    intro u hu
    have h : u ∈ planeNVBConformingFESpace p N :=
      N.conformingFE_of_cell_containment_internal M p
        (fun n => ⟨M.fineCell_coarseParentInternal N history n,
          M.fineCell_coarseParent_contains_internal N history n⟩) ⟨u, hu⟩
    simpa only [← planeNVBConformingFESubmodule_coe_internal p N,
      SetLike.mem_coe] using h)

theorem PlaneNVBMeshV2.coreFEInclusion_val_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1 ≤ q})
    (u : planeNVBConformingFESubmoduleInternal p M) :
    (M.coreFEInclusion_internal N history p u).val = u.val := rfl

theorem PlaneNVBMeshV2.coreCellResidualTime_restrict_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (i : Fin I.slabCount)
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (n : Fin N.val.leafNodes.length) :
    let m := M.fineCell_coarseParentInternal N history n
    let BN := PolynomialModule.map ℝ (M.coreFEInclusion_internal N history p) B
    let R := planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set volume
        (M.fineCell_coarseParent_contains_internal N history n)) ℝ
    planeNVBFECellResidualTimeInternal I N p BN f i n =
      R.compLp (planeNVBFECellResidualTimeInternal I M p B f i m) := by
  intro m BN R
  apply Lp.ext
  filter_upwards [planeNVBFECellResidualTime_ae_internal I N p BN f i n,
    planeNVBFECellResidualTime_ae_internal I M p B f i m,
    R.coeFn_compLp (planeNVBFECellResidualTimeInternal I M p B f i m)]
    with s hN hM hR
  rw [hN, hR, hM]
  have hBN : (PolynomialModule.eval s BN).val = (PolynomialModule.eval s B).val := by
    exact (congrArg Subtype.val
      (PolynomialModule.eval_map ℝ (M.coreFEInclusion_internal N history p) B s)).trans
      (M.coreFEInclusion_val_internal N history p _)
  have hDN : (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal BN)).val =
      (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)).val := by
    let SN := planeNVBConformingFESubmoduleInternal p N
    let SM := planeNVBConformingFESubmoduleInternal p M
    have heval (t : ℝ) : SN.subtypeL (PolynomialModule.eval t BN) =
        SM.subtypeL (PolynomialModule.eval t B) := by
      exact (congrArg Subtype.val
        (PolynomialModule.eval_map ℝ (M.coreFEInclusion_internal N history p) B t)).trans
        (M.coreFEInclusion_val_internal N history p _)
    have hN := SN.subtypeL.hasFDerivAt.comp_hasDerivAt s
      (heatPolynomialModule_hasDerivAt_eval_internal BN s)
    have hM := SM.subtypeL.hasFDerivAt.comp_hasDerivAt s
      (heatPolynomialModule_hasDerivAt_eval_internal B s)
    change SN.subtypeL (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal BN)) =
      SM.subtypeL (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B))
    change HasDerivAt (fun t : ℝ => SN.subtypeL (PolynomialModule.eval t BN))
      (SN.subtypeL (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal BN))) s at hN
    rw [funext heval] at hN
    exact hN.unique hM
  rw [hDN]
  exact N.coreCellResidual_restrict_internal M p n m
    (M.fineCell_coarseParent_contains_internal N history n)
    (PolynomialModule.eval s BN) (PolynomialModule.eval s B) hBN
    (f s) (PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)).val.value.val

end SpaceTimeOptimality.Optimality
