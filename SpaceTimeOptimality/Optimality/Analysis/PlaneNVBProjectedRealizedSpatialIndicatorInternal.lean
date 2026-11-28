module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedCoreResidualNormsInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCandidateCoreResidualFacetInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialIndicatorInternal

/-! The full directional spatial estimator of the core projection on the realized three-neighbor mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- The uncorrected core projection belongs to the realized slab trial space,
and its full spatial estimator is controlled by its local graph error and the spatial price. -/
theorem planeNVBProjected_realizedSpatialIndicator_price_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1 ≤ q}) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : {t : ℝ // 0 < t}} (F : TimePartition T)
      (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
      (S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (i : Fin S.time.slabCount)
      (W : PolynomialModule ℝ (SpatialH10 n₂ Ω)) (_ : ∀ m, j+2 < m → W.coeff m = 0)
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
      let U := S.neighborOverlayInternal
      let B := PolynomialModule.map ℝ ((S.spatial i).massProjectorInternal p).toLinearMap W
      let D := heatPolynomialModuleDerivativeInternal B
      let u := heatActualSolutionInternal n₂ Ω T x f
      let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
      let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
      let J := spatialGelfandPivotCLMInternal n₂ Ω
      ∃ q : planeNVBSlabFETrialInternal S.time U.spatial p k i,
        q.val = PolynomialModule.map ℝ ((S.spatial i).coreFEInclusion_internal
          (U.spatial i) (S.core_refines_neighborOverlay_internal i) p) B ∧
        (planeNVBFECollectiveSpatialIndicatorSqInternal S.time U.spatial p k i q f : ℝ) ≤
          K * ((∫ t in S.time.slab i, ‖dy t - J (PolynomialModule.eval t D).val.value.val‖^2 +
            ‖y t - (PolynomialModule.eval t B).val‖^2) +
            (planeNVBSearchCellForestPriceInternal F MF j p x hx f S.time i (S.spatial i) : ℝ)) := by
  obtain ⟨K,hK,bound⟩ := planeNVBProjected_coreResidualNorms_price_internal (a:=a) p
  refine ⟨K,hK,?_⟩
  intro T F MF j x hx S i W hW f k U B D u y dy J
  have hB := (planeNVBSpatialTransfer_corePolynomial_internal p (S.spatial i) k.val W hW).1
  let BN := PolynomialModule.map ℝ ((S.spatial i).coreFEInclusion_internal
    (U.spatial i) (S.core_refines_neighborOverlay_internal i) p) B
  let q : planeNVBSlabFETrialInternal S.time U.spatial p k i :=
    ⟨BN,S.corePolynomial_mem_candidateSlabTrial_internal p k i B hB⟩
  refine ⟨q,rfl,?_⟩
  let h (n : Fin (U.spatial i).val.leafNodes.length) :=
    (a.nodeTriangle ((U.spatial i).val.leafNodes.get n)).estimatorSizeInternal
  let hred (n : Fin (U.spatial i).val.leafNodes.length) :=
    (a.nodeTriangle ((planeNVBReducedSpatialInternal S.time U.spatial i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal S.time U.spatial i n))).estimatorSizeInternal
  let cell (n : Fin (U.spatial i).val.leafNodes.length) :=
    let R := planeNVBFECellResidualTimeInternal S.time (U.spatial i) p BN f i n
    (h n)^2*‖R‖^2+((hred n)^2-(h n)^2)*‖S.time.endpointComplementProjection i k.val _ R‖^2
  let face (e : (U.spatial i).directedFacetIndexInternal) :=
    let Z := planeNVBFEFacetJumpTimeInternal S.time (U.spatial i) p BN i e
    (h e.1)*‖Z‖^2+(hred e.1-h e.1)*‖S.time.endpointComplementProjection i k.val _ Z‖^2
  have expand : (planeNVBFECollectiveSpatialIndicatorSqInternal S.time U.spatial p k i q f : ℝ) =
      (∑ n,cell n)+ ∑ e,face e := by
    rw [(U.spatial i).directedFacet_sum_eq_nested_internal face,←Finset.sum_add_distrib]
    rfl
  rw [expand]
  exact (add_le_add (S.neighborOverlay_coreResidual_volumeTime_internal i p k.val B f)
    (S.neighborOverlay_coreResidual_facetTime_internal i p k.val B)).trans
    (bound F MF j x hx S.time i (S.spatial i) W f)

end SpaceTimeOptimality.Optimality
