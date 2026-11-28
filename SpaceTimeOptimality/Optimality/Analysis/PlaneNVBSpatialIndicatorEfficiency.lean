module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPrismDataOscillation
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBContinuousPolynomialSlabGraphErrorInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedCoreResidualNormsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayTemporalProjectionPairingInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointProjectorsInternal

/-! The spatial part of reliability/efficiency uses the active cell and
outgoing cell weights, the original load and the selected planar solution. -/

public section

open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem weighted_sq_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} (w : ℝ) (v : Lp E 2 μ) (g : ℝ → E) (h : ⇑v =ᵐ[μ] g) :
    Integrable (fun t => w * ‖g t‖^2) μ ∧ w * ‖v‖^2 = ∫ t, w * ‖g t‖^2 ∂μ := by
  refine ⟨(((memLp_congr_ae h).mp (Lp.memLp v)).integrable_norm_pow (p := 2) (by decide)).const_mul w,?_⟩
  rw [integral_const_mul,← real_inner_self_eq_norm_sq v,L2.inner_def]
  apply congrArg (w * ·)
  apply integral_congr_ae
  filter_upwards [h] with t ht
  exact (real_inner_self_eq_norm_sq (v t)).trans (congrArg (fun e : E => ‖e‖^2) ht)

private theorem uniform_bubble_norms (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ {T : {t : ℝ // 0 < t}} (x : SpatialH10 n₂ Ω)
      (I : TimePartition T) (i : Fin I.slabCount) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (W : PolynomialModule ℝ (SpatialH10 n₂ Ω))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let D := heatPolynomialModuleDerivativeInternal B
      let size := fun n : Fin M.val.leafNodes.length =>
        (a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal
      let u := heatActualSolutionInternal n₂ Ω T x f
      let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
      let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
      let J := spatialGelfandPivotCLMInternal n₂ Ω
      (∑ n, (size n)^2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2) +
        (∑ e : M.directedFacetIndexInternal, size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) ≤
        K * ((∫ t in I.slab i, ‖dy t - J (PolynomialModule.eval t D).val.value.val‖^2 +
          ‖y t - (PolynomialModule.eval t B).val‖^2) +
          (∑ n, (size n)^2 * ∫ t in I.slab i,
            let v := M.cellL2RestrictionInternal _ (List.get_mem _ n) (f t)
            ‖v - (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val v‖^2)) := by
  obtain ⟨K,hK,bound⟩ := exists_shape_uniform_projected_residualTimeEfficiency p σ hσ
  refine ⟨K,hK,?_⟩
  intro Ω r a hb hshape T x I i M W f B D size u y dy J
  let μ := volume.restrict (I.slab i)
  let cell (n : Fin M.val.leafNodes.length) (t : ℝ) :=
    size n ^ 2 * ‖M.facetCellResidualInternal p n (PolynomialModule.eval t B) (f t)
      (PolynomialModule.eval t D).val.value.val‖^2
  let face (e : M.directedFacetIndexInternal) (t : ℝ) :=
    size e.1 * ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2
  have hc n : Integrable (cell n) μ ∧ size n ^ 2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2 =
      ∫ t, cell n t ∂μ := weighted_sq_energy _ _ _ (planeNVBFECellResidualTime_ae_internal I M p B f i n)
  have he e : Integrable (face e) μ ∧ size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2 =
      ∫ t, face e t ∂μ := weighted_sq_energy _ _ _ (planeNVBFEFacetJumpTime_ae_internal I M p B i e)
  have hsize (n : Fin M.val.leafNodes.length) : (size n)^2 =
      volume.real (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hsum : (∑ n, size n ^ 2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2) +
      (∑ e : M.directedFacetIndexInternal, size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) =
      ∫ t, (∑ n, cell n t) + ∑ e, face e t ∂μ := by
    simp_rw [(hc _).2,(he _).2]
    rw [← integral_finsetSum _ (fun n _ => (hc n).1),← integral_finsetSum _ (fun e _ => (he e).1),
      ← integral_add (integrable_finsetSum _ (fun n _ => (hc n).1)) (integrable_finsetSum _ (fun e _ => (he e).1))]
  rw [hsum]
  dsimp only [cell,face]
  simp_rw [hsize]
  exact bound a hshape I i M W f x

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
  (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)

local notation "V₂" => SpatialH10 n₂ Ω
local notation "H₂" => SpatialL2 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

/-- The active physical triangle of a prism. -/
noncomputable abbrev PlaneNVBSpaceTimeMeshV2.activeIndicatorTriangle (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) :=
  a.nodeTriangle ((Q.spatial i).val.leafNodes.get n)

/-- The physical triangle containing the prism at its outgoing endpoint. -/
noncomputable abbrev PlaneNVBSpaceTimeMeshV2.outgoingIndicatorTriangle (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) :=
  a.nodeTriangle ((planeNVBReducedSpatialInternal Q.time Q.spatial i).val.leafNodes.get
    (planeNVBReducedCellIndexInternal Q.time Q.spatial i n))

/-- The maximum of the outgoing-to-active diameter ratios on the mesh,
with the lower bound one retained for an empty family. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.outgoingDiameterRatio : ℝ :=
  let Cell := Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).val.leafNodes.length
  max 1 ((Finset.univ.sup (fun z : Cell =>
    (Metric.diam (Q.outgoingIndicatorTriangle z.1 z.2).triangle.closedInterior /
      Metric.diam (Q.activeIndicatorTriangle z.1 z.2).triangle.closedInterior).toNNReal) : NNReal) : ℝ)

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
theorem PlaneNVBSpaceTimeMeshV2.one_le_outgoingDiameterRatio : 1 ≤ Q.outgoingDiameterRatio :=
  le_max_left ..

private theorem size_ratio (σ : ℝ) (hσ : 1 ≤ σ)
    (shape : ∀ z : PlaneNVBNode r, let K := (a.nodeTriangle z).triangle.closedInterior
      Metric.diam K ^ 2 ≤ σ * volume.real K) (i : Fin Q.time.slabCount)
    (n : Fin (Q.spatial i).val.leafNodes.length) :
    (Q.outgoingIndicatorTriangle i n).estimatorSizeInternal ≤
      (Real.sqrt σ * Q.outgoingDiameterRatio) * (Q.activeIndicatorTriangle i n).estimatorSizeInternal := by
  let A := Q.activeIndicatorTriangle i n
  let B := Q.outgoingIndicatorTriangle i n
  let d := Metric.diam A.triangle.closedInterior
  let D := Metric.diam B.triangle.closedInterior
  have hd : 0 < d := (Q.spatial i).cellDiameter_pos_internal n
  have hdB : D / d ≤ Q.outgoingDiameterRatio := by
    let Cell := Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).val.leafNodes.length
    let r (z : Cell) := (Metric.diam (Q.outgoingIndicatorTriangle z.1 z.2).triangle.closedInterior /
      Metric.diam (Q.activeIndicatorTriangle z.1 z.2).triangle.closedInterior).toNNReal
    have hr : r ⟨i,n⟩ ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ _)
    have hr' : ((r ⟨i,n⟩ : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.mpr hr
    change ((D/d).toNNReal : ℝ) ≤ _ at hr'
    rw [Real.coe_toNNReal _ (div_nonneg Metric.diam_nonneg hd.le)] at hr'
    exact hr'.trans (le_max_right ..)
  have sA : d ≤ Real.sqrt σ * A.estimatorSizeInternal := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hσ)]
    change d ^ 2 ≤ σ * (Real.sqrt (volume.real A.triangle.closedInterior))^2
    rw [Real.sq_sqrt A.area_pos_internal.le]
    exact shape _
  have sB : B.estimatorSizeInternal ≤ D := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Metric.diam_nonneg, by linarith only [B.area_le_diam_sq_internal, sq_nonneg D]⟩
  have hΛ : 0 ≤ Q.outgoingDiameterRatio := zero_le_one.trans (le_max_left ..)
  calc
    _ ≤ D := sB
    _ ≤ Q.outgoingDiameterRatio * d := (div_le_iff₀ hd).mp hdB
    _ ≤ Q.outgoingDiameterRatio * (Real.sqrt σ * A.estimatorSizeInternal) :=
      mul_le_mul_of_nonneg_left sA hΛ
    _ = _ := by ring

private theorem weighted_complement_le (I : TimePartition T) (i : Fin I.slabCount) (k : ℕ)
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : Lp Z 2 (volume.restrict (I.slab i))) {u w : ℝ} (hw : u ≤ w) :
    u * ‖v‖^2 + (w-u) * ‖I.endpointComplementProjection i k Z v‖^2 ≤ w * ‖v‖^2 := by
  have hc : ‖I.endpointComplementProjection i k Z v‖ ≤ ‖v‖ := by
    let U := heatEndpointZeroTemporalPolynomialSubmodule Z (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) k
    change ‖Uᗮ.starProjection v‖ ≤ ‖v‖
    exact Uᗮ.norm_starProjection_apply_le v
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sub_nonneg.mpr hw)
  linarith only [h]

/-- The complete per-prism spatial indicator is bounded by the time-integrated
residual and face jumps with the outgoing weights (the Radau companion paper). -/
theorem PlaneNVBSpaceTimeMeshV2.spatialIndicator_le_outgoing
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (i : Fin Q.time.slabCount)
    (B : planeNVBSlabFETrialInternal Q.time Q.spatial p k i) (f : Lp H₂ 2 μT)
    (n : Fin (Q.spatial i).val.leafNodes.length) :
    let H := (Q.outgoingIndicatorTriangle i n).estimatorSizeInternal
    let R := planeNVBFECellResidualTimeInternal Q.time (Q.spatial i) p B.val f i n
    (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k i B f n).val ≤
      H^2 * ‖R‖^2 + ∑ l : Fin 3, ∑ s : (Q.spatial i).facetNeighborsInternal n l,
        H * ‖planeNVBFEFacetJumpTimeInternal Q.time (Q.spatial i) p B.val i ⟨n,l,s⟩‖^2 := by
  intro H R
  have h := planeNVBReducedCell_size_internal Q.time Q.spatial i n
  apply add_le_add (weighted_complement_le Q.time i k.val R (pow_le_pow_left₀ h.1.le h.2 2))
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun s _ =>
    weighted_complement_le Q.time i k.val _ h.2

private theorem indicator_active (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (B : planeNVBSlabFETrialInternal Q.time Q.spatial p k i)
    (f : Lp H₂ 2 μT) (L : ℝ) (hL : 1 ≤ L)
    (ratio : ∀ n, (Q.outgoingIndicatorTriangle i n).estimatorSizeInternal ≤
      L * (Q.activeIndicatorTriangle i n).estimatorSizeInternal) :
    let h n := (Q.activeIndicatorTriangle i n).estimatorSizeInternal
    (∑ n, (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k i B f n).val) ≤
      L^2 * ((∑ n, (h n)^2 * ‖planeNVBFECellResidualTimeInternal Q.time (Q.spatial i) p B.val f i n‖^2) +
        ∑ e : (Q.spatial i).directedFacetIndexInternal,
          h e.1 * ‖planeNVBFEFacetJumpTimeInternal Q.time (Q.spatial i) p B.val i e‖^2) := by
  intro h
  let N := Q.spatial i
  let H n := (Q.outgoingIndicatorTriangle i n).estimatorSizeInternal
  let V n := ‖planeNVBFECellResidualTimeInternal Q.time N p B.val f i n‖^2
  let F (e : N.directedFacetIndexInternal) := ‖planeNVBFEFacetJumpTimeInternal Q.time N p B.val i e‖^2
  let v n := (h n)^2 * V n
  let face (e : N.directedFacetIndexInternal) := h e.1 * F e
  let patch n := ∑ l : Fin 3, ∑ s : N.facetNeighborsInternal n l, face ⟨n,l,s⟩
  have hL' : L ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have each (n) : (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k i B f n).val ≤
      L^2 * (v n + patch n) := by
    have nonneg : 0 ≤ H n := Real.sqrt_nonneg _
    have vol : H n ^ 2 * V n ≤ L^2 * v n := by
      have hr := (pow_le_pow_left₀ nonneg (ratio n) 2).trans_eq (mul_pow ..)
      exact (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq (mul_assoc ..)
    have jump (e : N.directedFacetIndexInternal) :
        H e.1 * F e ≤ L^2 * face e := by
      have hp := (planeNVBReducedCell_size_internal Q.time Q.spatial i e.1).1.le
      have size := (ratio e.1).trans (mul_le_mul_of_nonneg_right hL' hp)
      exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans_eq (mul_assoc ..)
    have faces : (∑ l : Fin 3,∑ s : N.facetNeighborsInternal n l,
        H n * F ⟨n,l,s⟩) ≤ L^2 * patch n := by
      calc
        _ ≤ ∑ l : Fin 3, L^2 * ∑ s : N.facetNeighborsInternal n l,face ⟨n,l,s⟩ :=
          Finset.sum_le_sum fun l _ =>
            (Finset.sum_le_sum fun s _ => jump ⟨n,l,s⟩).trans_eq (Finset.mul_sum ..).symm
        _ = _ := (Finset.mul_sum ..).symm
    exact (Q.spatialIndicator_le_outgoing p k i B f n).trans
      ((add_le_add vol faces).trans_eq (mul_add ..).symm)
  calc
    _ ≤ ∑ n,L^2 * (v n + patch n) := Finset.sum_le_sum fun n _ => each n
    _ = L^2 * ∑ n,(v n + patch n) := (Finset.mul_sum ..).symm
    _ = _ := congrArg (L^2 * ·)
      (Finset.sum_add_distrib.trans (congrArg ((∑ n,v n) + ·) (N.directedFacet_sum_eq_nested_internal face).symm))

/-- Squared data oscillation on a single physical prism, with outgoing cell
area and temporal degree `j+1 = k−1` for the local tensor projection. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.spatialPrismDataOscillationSq (p : {q : ℕ // 1 ≤ q})
    (j : ℕ) (f : Lp H₂ 2 μT) (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) : ℝ :=
  let v := ((Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n)).compLp
    (Q.time.overlayOpenRestrictInternal i f)
  (Q.outgoingIndicatorTriangle i n).estimatorSizeInternal^2 *
    (Q.activeIndicatorTriangle i n).prismDataErrorSq p.val (j+1) _ _ v

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
theorem PlaneNVBSpaceTimeMeshV2.spatialPrismDataOscillationSq_nonneg (p : {q : ℕ // 1 ≤ q})
    (j : ℕ) (f : Lp H₂ 2 μT) (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) :
    0 ≤ Q.spatialPrismDataOscillationSq p j f i n :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
private theorem spatial_osc_le (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (f : Lp H₂ 2 μT)
    (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) :
    let A := Q.activeIndicatorTriangle i n
    A.estimatorSizeInternal^2 * (∫ t in Q.time.slab i,
      let v := (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n) (f t)
      ‖v - A.searchValueProjectorInternal p.val v‖^2) ≤ Q.spatialPrismDataOscillationSq p j f i n := by
  intro A
  let R := (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n)
  let F := Q.time.overlayOpenRestrictInternal i f
  let v := R.compLp F
  have hμ := heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i
  rw [← hμ]
  have hv : ⇑v =ᵐ[volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))] fun t => R (f t) := by
    filter_upwards [R.coeFn_compLp F, ((Lp.memLp f).mono_measure
      (heatTimeSlabMeasure_le_global_internal T Q.time i)).coeFn_toLp] with t h₁ h₂
    exact h₁.trans (congrArg R h₂)
  have he : (∫ t in Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ),
      ‖R (f t) - A.searchValueProjectorInternal p.val (R (f t))‖^2) =
        ∫ t in Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ),
          ‖v t - A.searchValueProjectorInternal p.val (v t)‖^2 :=
    integral_congr_ae (hv.symm.mono fun _ ht => congrArg (fun x => ‖x - A.searchValueProjectorInternal p.val x‖^2) ht)
  dsimp only
  change A.estimatorSizeInternal^2 * _ ≤ _
  rw [show (∫ t in Ioo _ _, ‖R (f t) - A.searchValueProjectorInternal p.val (R (f t))‖^2) = _ from he]
  exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (planeNVBReducedCell_size_internal Q.time Q.spatial i n).2 2)
    (A.spatialProjection_error_le_prismDataErrorSq p.val (j+1) _ _ v)
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 1200000 in
/-- Spatial efficiency in the graph-error form of Theorem 4.2. The diameter
ratio multiplies the combined error and data term. All constants precede
the initial forest, mesh, time horizon, original data, and temporal degree. -/
theorem planeNVB_shape_uniform_spatial_efficiency (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let u := heatActualSolutionInternal n₂ Ω T x f
      ∑ i, ∑ n, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val ≤
        C * Q.outgoingDiameterRatio^2 * (‖heatAmbientGraphPointInternal n₂ Ω T u -
          planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖^2 +
          ∑ i, ∑ n, Q.spatialPrismDataOscillationSq p j f i n) := by
  obtain ⟨K,hK,bubble⟩ := uniform_bubble_norms p σ hσ
  refine ⟨σ*K, mul_pos (zero_lt_one.trans_le hσ) hK, ?_⟩
  intro Ω r a hb hshape T Q j x hx f u
  let k : {q : ℕ // 2 ≤ q} := ⟨j+2,by omega⟩
  let L := Real.sqrt σ * Q.outgoingDiameterRatio
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt hσ) (le_max_left ..)
  let P := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  let A := Q.trialStageAmbientInternal p k P
  have hA := (Q.trialStageAmbient_iff p k P A).2 rfl
  let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
  let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
  let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
  let err (i : Fin Q.time.slabCount) := ∫ t in Q.time.slab i,
    ‖dy t - J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i)))‖^2 +
      ‖y t - PolynomialModule.eval t (P.val i)‖^2
  have hg := (planeNVB_continuousPolynomial_slabGraphError_internal Q.time A.2 A.1 hA.2.1 P.val hA.1).2.2 u
  have hX : A.2 = planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f :=
    (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.2
  change ∑ i, err i ≤ ‖heatAmbientGraphPointInternal n₂ Ω T u - heatAmbientGraphPointInternal n₂ Ω T A.2‖^2 at hg
  rw [hX] at hg
  have hlocal (i) : ∑ n, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val ≤
      L^2 * (K * (err i + ∑ n, Q.spatialPrismDataOscillationSq p j f i n)) := by
    let N := Q.spatial i
    let B := (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose
    have lift := Q.selectedFullTrial_slabLift_eq_internal p j x hx f i
    have hid n : (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k i B f n).val =
        (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val := by
      change (planeNVBFEPrismSpatialIndicatorSqInternal _ _ _ _ _ (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose _ _).val = _
      rw [lift]
      exact congrArg Subtype.val (planeNVBFEPrismSpatialIndicatorSq_selected_internal Q.time Q.spatial j p x hx f i n)
    simp_rw [← hid]
    apply (indicator_active Q p k i B f L hL (size_ratio Q σ hσ hshape i)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    let S := planeNVBConformingFESubmoduleInternal p N
    have hmap := (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose_spec.1
    have hb : PolynomialModule.map ℝ (N.massProjectorInternal p).toLinearMap (P.val i) = B.val := by
      rw [← hmap]
      apply PolynomialModule.coeff_injective
      ext m
      exact congrArg Subtype.val (N.localMassProjector_fixes_internal p (B.val.coeff m))
    have h := bubble a hshape x Q.time i N (P.val i) f
    dsimp only at h
    rw [hb] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply add_le_add _ (Finset.sum_le_sum fun n _ => spatial_osc_le Q p j f i n)
    apply le_of_eq
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    have hv := (planeNVBProjectedTimeFELift_spec_internal Q.time Q.spatial j p x hx f i).2.1 t
    have hd := planeNVBProjectedTimeFELift_derivative_internal Q.time Q.spatial j p x hx f i t
    have hP := congrFun (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.1 i
    dsimp only at hv hd
    change _ = ‖dy t - J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i)))‖^2 +
      ‖y t - PolynomialModule.eval t (P.val i)‖^2
    have beq : B.val = planeNVBProjectedTimeFELiftInternal Q.time Q.spatial j p x hx f i :=
      congrArg Subtype.val lift
    dsimp only [P] at hP ⊢
    rw [beq,hd,hv,hP]
    rfl
  calc
    _ ≤ ∑ i, L^2 * (K * (err i + ∑ n, Q.spatialPrismDataOscillationSq p j f i n)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ = (σ*K) * Q.outgoingDiameterRatio^2 * ((∑ i, err i) + ∑ i, ∑ n, Q.spatialPrismDataOscillationSq p j f i n) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      dsimp only [L]
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hσ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hg le_rfl)
      (mul_nonneg (mul_nonneg (zero_le_one.trans hσ) hK.le) (sq_nonneg _))

/-- Spatial efficiency on a fixed forest with its actual outgoing diameter ratio. -/
theorem planeNVB_selected_spatial_efficiency
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let u := heatActualSolutionInternal n₂ Ω T x f
      ∑ i, ∑ n, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val ≤
        C * Q.outgoingDiameterRatio^2 * (‖heatAmbientGraphPointInternal n₂ Ω T u -
          planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖^2 +
          ∑ i, ∑ n, Q.spatialPrismDataOscillationSq p j f i n) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := planeNVB_shape_uniform_spatial_efficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
