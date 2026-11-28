module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayProjectedLoadMembershipInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedLoadProjectionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingInternal

/-! The original projected full-dual loads at nested planar endpoints differ
by at most the temporal data term of the starting measured estimator. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "D₂" => SpatialH10Dual n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The actual selected projected load is the slabwise degree-k projection
of the same original forcing on the full dual Hilbert space. -/
theorem planeNVBSelectedLoad_openProjection_internal
    (Q : SpaceTime) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (i : Fin Q.time.slabCount) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
    let d := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial (k.val-2) p x hx f).choose
    let g := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f
    Q.time.overlayOpenRestrictInternal i d = heatHilbertSlabPolynomialProjection_internal k.val
      _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (Q.time.overlayOpenRestrictInternal i g) := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  intro d g
  have hlo : 0≤Q.time.cut i.castSucc := by
    rw [←Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
  have hhi : Q.time.cut i.succ≤T.val := by
    rw [←Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  rw [Q.time.overlayOpenRestrict_eq_subinterval_internal i hlo hhi d,
    Q.time.overlayOpenRestrict_eq_subinterval_internal i hlo hhi g,
    heatPivot_global_restrict_internal n₂ Ω T Q.time f i hlo hhi]
  simpa only [Nat.sub_add_cancel k.property] using
    planeNVBSelectedAlternateLoad_projection_internal Q.time Q.spatial (k.val-2) p x hx f i hlo hhi

/-- Constant-one endpoint data bound, using the true starting full-dual
projection residual. The initial datum is propagated by actual reachability. -/
theorem planeNVBProjectedData_endpoint_sq_le_internal
    (Q U : SpaceTime) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
    let hxU := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k reach p hx
    let dQ := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial (k.val-2) p x hx f).choose
    let dU := (planeNVBSelectedAlternateGalerkin_internal U.time U.spatial (k.val-2) p x hxU f).choose
    let g := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f
    ‖dU-dQ‖^2 ≤ ∑ i, ‖Q.time.overlayOpenRestrictInternal i g-
      heatHilbertSlabPolynomialProjection_internal k.val _ _
        (Q.time.cut_strictMono i.castSucc_lt_succ) (Q.time.overlayOpenRestrictInternal i g)‖^2 := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  intro hxU dQ dU g
  have h := Q.time.projectedLoad_endpoint_distance_internal U.time k.val (fun i => by
    obtain ⟨j,hj,_⟩ := (Q.reachable_parent_internal reach).2 i
    exact ⟨j,hj⟩) dQ dU g
    (planeNVBSelectedLoad_openProjection_internal Q p k x hx f)
    (planeNVBSelectedLoad_openProjection_internal U p k x hxU f)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [Q.time.norm_sq_sum_open_restrictions_internal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Q.time.overlayOpenRestrict_sub_internal,
    planeNVBSelectedLoad_openProjection_internal Q p k x hx f i]

/-- Every actual temporal indicator contains the entire projected-load
residual on its slab. Its derivative witness is obtained from the measured
indicator's characterization, never assumed as an extra regularity premise. -/
theorem planeNVBMeasuredTime_loadProjection_sq_le_internal
    (Q : SpaceTime) (I₀ : TimePartition T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (hI : I₀.IsEqualMSectionRefinement ⟨(k.val-2)+2,by omega⟩ Q.time)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f)
    (i : Fin Q.time.slabCount) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
    let g := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f
    let gᵢ := Q.time.overlayOpenRestrictInternal i g
    ‖gᵢ-heatHilbertSlabPolynomialProjection_internal k.val _ _
      (Q.time.cut_strictMono i.castSucc_lt_succ) gᵢ‖^2 ≤
      (Q.measuredLocalSqInternal I₀ (k.val-2) hI p x hx f hf (.inl i)).val := by
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace D₂ := by unfold SpatialH10Dual; infer_instance
  intro g gᵢ
  obtain ⟨w,⟨F,hF,hrep,hinc⟩,hη⟩ := Q.measuredLocalSq_time_internal I₀ (k.val-2) hI p x hx f hf i
  have hg : HasSlabLoadDerivativeInternal (fun t => gᵢ t) (Q.time.cut i.castSucc) (Q.time.cut i.succ) w := by
    refine ⟨F,hF,?_,hinc⟩
    have hres : ⇑gᵢ =ᵐ[volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))] g :=
      MemLp.coeFn_toLp _
    filter_upwards [hrep,hres,((spatialGelfandPivotCLMInternal n₂ Ω).coeFn_compLp f).filter_mono
      (ae_mono (heatTimeSlabMeasure_le_global_internal T Q.time i))] with t hFv hr hp
    exact hFv.trans (hp.symm.trans hr.symm)
  apply (heatLoadProjection_sq_le_oscillation_internal k _ _
    (Q.time.cut_strictMono i.castSucc_lt_succ) gᵢ w hg).trans
  rw [hη]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The original full-dual projected-load change over nested endpoints
is bounded by the starting measured estimator, with coefficient one. -/
theorem planeNVBProjectedData_endpoint_le_estimator_internal
    (Q U : SpaceTime) (I₀ : TimePartition T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (hI : I₀.IsEqualMSectionRefinement ⟨(k.val-2)+2,by omega⟩ Q.time)
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f) :
    let hxU := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k reach p hx
    let dQ := (planeNVBSelectedAlternateGalerkin_internal Q.time Q.spatial (k.val-2) p x hx f).choose
    let dU := (planeNVBSelectedAlternateGalerkin_internal U.time U.spatial (k.val-2) p x hxU f).choose
    ‖dU-dQ‖^2 ≤ (Q.measuredEstimatorInternal I₀ (k.val-2) hI p x hx f hf)^2 := by
  intro hxU dQ dU
  apply (planeNVBProjectedData_endpoint_sq_le_internal Q U p k reach x hx f).trans
  rw [Q.measuredEstimator_sq_internal I₀ (k.val-2) hI p x hx f hf]
  apply le_trans (b:=∑ i,(Q.measuredLocalSqInternal I₀ (k.val-2) hI p x hx f hf (.inl i)).val)
  · exact Finset.sum_le_sum fun i _ => planeNVBMeasuredTime_loadProjection_sq_le_internal Q I₀ p k hI x hx f hf i
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun n _ =>
      (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial (k.val-2) p x hx f i n).property)

end SpaceTimeOptimality.Optimality
