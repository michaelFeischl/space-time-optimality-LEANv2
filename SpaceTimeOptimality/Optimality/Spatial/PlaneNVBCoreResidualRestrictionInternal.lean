module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualCellsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetParentInternal

/-! Restriction of a single physical FE polynomial and its residual from a
containing planar coarse triangle to an actual fine triangle. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem nested_cell_value_restriction
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (N M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (n : Fin N.val.leafNodes.length) (m : Fin M.val.leafNodes.length)
    (h : (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior)
    (v : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let R := planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set volume h) ℝ
    N.cellL2RestrictionInternal _ (List.get_mem _ n) v =
      R (M.cellL2RestrictionInternal _ (List.get_mem _ m) v) := by
  intro R
  apply Lp.ext
  let hμ := Measure.restrict_mono_set volume h
  filter_upwards [N.cellL2Restriction_ae_internal _ (List.get_mem _ n) v,
    (M.cellL2Restriction_ae_internal _ (List.get_mem _ m) v).filter_mono (ae_mono hμ),
    planeNVBSearchCellRestrictLp_ae_internal hμ
      (M.cellL2RestrictionInternal _ (List.get_mem _ m) v)] with y hn hm hr
  exact hn.trans (hm.symm.trans hr.symm)

theorem PlaneNVBMeshV2.coreCellLaplacian_restrict_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (N M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (n : Fin N.val.leafNodes.length) (m : Fin M.val.leafNodes.length)
    (h : (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior)
    (u : planeNVBConformingFESubmoduleInternal p N)
    (v : planeNVBConformingFESubmoduleInternal p M)
    (huv : u.val = v.val) :
    let R := planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set volume h) ℝ
    N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) u =
      R (M.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ m) v) := by
  intro R
  have hp := N.cellPolynomial_eq_of_nestedCell_internal M p n m h u v huv
  apply Lp.ext
  let hμ := Measure.restrict_mono_set volume h
  filter_upwards [N.cellCoordinateLaplacianLp_ae_internal p _ (List.get_mem _ n) u,
    (M.cellCoordinateLaplacianLp_ae_internal p _ (List.get_mem _ m) v).filter_mono (ae_mono hμ),
    planeNVBSearchCellRestrictLp_ae_internal hμ
      (M.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ m) v)] with y hn hm hr
  rw [hn, hr, hm, hp]

theorem PlaneNVBMeshV2.coreCellResidual_restrict_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (N M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (n : Fin N.val.leafNodes.length) (m : Fin M.val.leafNodes.length)
    (h : (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior)
    (u : planeNVBConformingFESubmoduleInternal p N)
    (v : planeNVBConformingFESubmoduleInternal p M)
    (huv : u.val = v.val)
    (f d : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let R := planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set volume h) ℝ
    N.facetCellResidualInternal p n u f d =
      R (M.facetCellResidualInternal p m v f d) := by
  intro R
  change N.cellL2RestrictionInternal _ _ f - N.cellL2RestrictionInternal _ _ d +
    N.cellCoordinateLaplacianLp_internal p _ _ u =
      R (M.cellL2RestrictionInternal _ _ f - M.cellL2RestrictionInternal _ _ d +
        M.cellCoordinateLaplacianLp_internal p _ _ v)
  rw [map_add, map_sub,
    nested_cell_value_restriction N M n m h f,
    nested_cell_value_restriction N M n m h d,
    N.coreCellLaplacian_restrict_internal M p n m h u v huv]

theorem PlaneNVBMeshV2.conformingFE_of_cell_containment_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (N M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (hcontain : ∀ n : Fin N.val.leafNodes.length,
      ∃ m : Fin M.val.leafNodes.length,
        (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    u.val ∈ planeNVBConformingFESpace p N := by
  change ∀ C ∈ N.val.cells,
    heatCellwiseDegreeLE ⟨2, Nat.zero_lt_succ 1⟩ Ω p C u.val
  intro C hC
  obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp hC
  obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hnode
  obtain ⟨m, hm⟩ := hcontain n
  have hmc : (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior ∈ M.val.cells :=
    List.mem_map.mpr ⟨_, List.get_mem _ m, rfl⟩
  have hu : u.val ∈ planeNVBConformingFESpace p M := by
    simpa only [← planeNVBConformingFESubmodule_coe_internal p M, SetLike.mem_coe] using u.property
  obtain ⟨q, hq, hqae⟩ := hu _ hmc
  exact ⟨q, hq,
    hqae.filter_mono (ae_mono (Measure.restrict_mono_set
      (volume.restrict (Ω : Set NVBPlane)) hm))⟩

theorem PlaneNVBMeshV2.coreProjectedResidual_refinement_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (n : Fin N.val.leafNodes.length) (s : ℝ)
    (f : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let D := heatPolynomialModuleDerivativeInternal B
    let m := M.fineCell_coarseParentInternal N history n
    let bM := PolynomialModule.eval s B
    let bN : planeNVBConformingFESubmoduleInternal p N :=
      ⟨bM.val, by
        simpa only [← planeNVBConformingFESubmodule_coe_internal p N, SetLike.mem_coe]
          using N.conformingFE_of_cell_containment_internal M p
            (fun z => ⟨M.fineCell_coarseParentInternal N history z,
              M.fineCell_coarseParent_contains_internal N history z⟩) bM⟩
    let R := planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set volume
        (M.fineCell_coarseParent_contains_internal N history n)) ℝ
    N.facetCellResidualInternal p n bN f (PolynomialModule.eval s D).val.value.val =
      R (M.facetCellResidualInternal p m bM f (PolynomialModule.eval s D).val.value.val) := by
  intro B D m bM bN R
  exact N.coreCellResidual_restrict_internal M p n m
    (M.fineCell_coarseParent_contains_internal N history n) bN bM rfl
    f (PolynomialModule.eval s D).val.value.val

end SpaceTimeOptimality.Optimality
