module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCandidateCoreResidualVolumeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFacetInverseTransferInternal

/-! Time-integrated directed facet transfer for the actual three-neighbor
realization, with the physical reduced-parent size and no ratio hypothesis. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem weighted_jump_time_integral
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (i : Fin I.slabCount)
    (N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p N))
    (w : N.directedFacetIndexInternal → ℝ) :
    (∑ e, w e * ‖planeNVBFEFacetJumpTimeInternal I N p B i e‖^2) =
      (∫ t in I.slab i, ∑ e, w e *
        ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2) ∧
    IntegrableOn (fun t => ∑ e, w e *
      ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2)
      (I.slab i) volume := by
  classical
  let energy (e : N.directedFacetIndexInternal) (t : ℝ) :=
    w e * ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2
  have integrable (e : N.directedFacetIndexInternal) : IntegrableOn (energy e) (I.slab i) volume := by
    have mem := (memLp_congr_ae (planeNVBFEFacetJumpTime_ae_internal I N p B i e)).mp
      (Lp.memLp (planeNVBFEFacetJumpTimeInternal I N p B i e))
    exact (mem.integrable_norm_pow (p := 2) (by decide)).const_mul (w e)
  have single (e : N.directedFacetIndexInternal) :
      w e * ‖planeNVBFEFacetJumpTimeInternal I N p B i e‖^2 =
        ∫ t in I.slab i, energy e t := by
    change w e * _ = ∫ t in I.slab i, w e * _
    rw [integral_const_mul]
    apply congrArg (w e * ·)
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [planeNVBFEFacetJumpTime_ae_internal I N p B i e] with t ht
    exact (real_inner_self_eq_norm_sq _).trans (congrArg (fun q => ‖q‖^2) ht)
  refine ⟨?_,integrable_finsetSum _ (fun e _ => integrable e)⟩
  simp_rw [single]
  exact (integral_finsetSum _ (fun e _ => integrable e)).symm

private theorem weighted_endpoint_le
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (c d h : ℝ) (hcd : c ≤ d) (hdh : d ≤ h)
    (v : Lp Z 2 (volume.restrict (Ioc a b))) :
    c * ‖v‖^2 + (d-c) * ‖heatEndpointComplementProjection Z a b hab k v‖^2 ≤ h * ‖v‖^2 := by
  have hp : ‖heatEndpointComplementProjection Z a b hab k v‖ ≤ ‖v‖ := by
    change ‖((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).starProjection v‖ ≤ _
    exact ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).norm_starProjection_apply_le v
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  calc
    _ ≤ c * ‖v‖^2 + (d-c) * ‖v‖^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp2 (sub_nonneg.mpr hcd))
    _ = d * ‖v‖^2 := by rw [← add_mul,add_comm c (d-c),sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right hdh (sq_nonneg _)

/-- The directed facet part of the actual candidate indicator for a core
polynomial is bounded by its core directed jump energy, with coefficient one. -/
theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_coreResidual_facetTime_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (i : Fin M.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M.spatial i))) :
    let U := M.neighborOverlayInternal
    let history := M.core_refines_neighborOverlay_internal i
    let BN := PolynomialModule.map ℝ
      ((M.spatial i).coreFEInclusion_internal (U.spatial i) history p) B
    (∑ e : (U.spatial i).directedFacetIndexInternal,
      let C := a.nodeTriangle ((U.spatial i).val.leafNodes.get e.1)
      let D := a.nodeTriangle ((planeNVBReducedSpatialInternal M.time U.spatial i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal M.time U.spatial i e.1))
      let v := planeNVBFEFacetJumpTimeInternal M.time (U.spatial i) p BN i e
      C.estimatorSizeInternal * ‖v‖^2 +
        (D.estimatorSizeInternal-C.estimatorSizeInternal) *
          ‖M.time.endpointComplementProjection i k _ v‖^2) ≤
    ∑ e : (M.spatial i).directedFacetIndexInternal,
      let C := a.nodeTriangle ((M.spatial i).val.leafNodes.get e.1)
      let w := planeNVBFEFacetJumpTimeInternal M.time (M.spatial i) p B i e
      C.estimatorSizeInternal * ‖w‖^2 := by
  classical
  intro U history BN
  let K := M.spatial i
  let N := U.spatial i
  let parent := K.fineCell_coarseParentInternal N history
  let weight (m : Fin K.val.leafNodes.length) :=
    (a.nodeTriangle (K.val.leafNodes.get m)).estimatorSizeInternal
  have point (e : N.directedFacetIndexInternal) :
      let C := a.nodeTriangle (N.val.leafNodes.get e.1)
      let D := a.nodeTriangle ((planeNVBReducedSpatialInternal M.time U.spatial i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal M.time U.spatial i e.1))
      let v := planeNVBFEFacetJumpTimeInternal M.time N p BN i e
      C.estimatorSizeInternal * ‖v‖^2 +
        (D.estimatorSizeInternal-C.estimatorSizeInternal) *
          ‖M.time.endpointComplementProjection i k _ v‖^2 ≤ weight (parent e.1) * ‖v‖^2 := by
    intro C D v
    have hcd := (planeNVBReducedCell_size_internal M.time U.spatial i e.1).2
    have hd : D.estimatorSizeInternal ≤ weight (parent e.1) :=
      Real.sqrt_le_sqrt (measureReal_mono (M.neighborOverlay_reduced_parent_contains_internal i e.1)
        (a.nodeTriangle (K.val.leafNodes.get (parent e.1))).triangle.isCompact_closedInterior.measure_ne_top)
    exact weighted_endpoint_le _ _ (M.time.cut_strictMono i.castSucc_lt_succ) k
      C.estimatorSizeInternal D.estimatorSizeInternal (weight (parent e.1)) hcd hd v
  have fineIntegral := weighted_jump_time_integral M.time i N p BN (fun e => weight (parent e.1))
  have coreIntegral := weighted_jump_time_integral M.time i K p B (fun e => weight e.1)
  have spatial (t : ℝ) :
      (∑ e : N.directedFacetIndexInternal, weight (parent e.1) *
        ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t BN)‖^2) ≤
      ∑ e : K.directedFacetIndexInternal, weight e.1 *
        ‖K.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2 := by
    have he : PolynomialModule.eval t BN = K.coreFEFineLiftInternal N p history (PolynomialModule.eval t B) :=
      (PolynomialModule.eval_map ℝ (K.coreFEInclusion_internal N history p) B t).trans (Subtype.ext rfl)
    rw [he]
    exact K.coreFEFineFacetJump_weighted_sum_internal N history p (PolynomialModule.eval t B)
      weight (fun _ => Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ e : N.directedFacetIndexInternal, weight (parent e.1) *
        ‖planeNVBFEFacetJumpTimeInternal M.time N p BN i e‖^2 :=
      Finset.sum_le_sum (fun e _ => point e)
    _ = _ := fineIntegral.1
    _ ≤ _ := integral_mono fineIntegral.2 coreIntegral.2 spatial
    _ = _ := coreIntegral.1.symm

end SpaceTimeOptimality.Optimality
