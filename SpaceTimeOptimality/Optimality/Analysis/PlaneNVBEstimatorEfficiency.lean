module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialIndicatorEfficiency
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalIndicatorEfficiency
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTemporalIndicatorIdentification

/-! The efficiency half of Theorem 4.2 for the actual selected planar solution. -/

public section

open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem sum_sqrt_estimator_le {θ η E r t x C L : ℝ}
    (hE : 0 ≤ E) (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hrE : r ≤ 2*E)
    (hθ : θ ≤ 9*(r^2+t)) (hη : η ≤ C*L^2*(E^2+x)) :
    Real.sqrt θ + Real.sqrt η ≤ (6+Real.sqrt C)*L*(E+Real.sqrt t+Real.sqrt x) := by
  have hl : 0 ≤ L := zero_le_one.trans hL
  have θb : Real.sqrt θ ≤ 3*(2*E+Real.sqrt t) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := pow_le_pow_left₀ hr hrE 2
    nlinarith only [hθ,h,Real.sq_sqrt ht,mul_nonneg hE (Real.sqrt_nonneg t)]
  have ηb : Real.sqrt η ≤ Real.sqrt C*L*(E+Real.sqrt x) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt hC]
    apply hη.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (sq_nonneg _))
    nlinarith only [Real.sq_sqrt hx,mul_nonneg hE (Real.sqrt_nonneg x)]
  have ht' : 3*(2*E+Real.sqrt t) ≤ 6 * (E+Real.sqrt t+Real.sqrt x) := by
    linarith only [Real.sqrt_nonneg t,Real.sqrt_nonneg x]
  have hn : 0 ≤ E+Real.sqrt t+Real.sqrt x := by positivity
  have htL := mul_le_mul_of_nonneg_right hL (mul_nonneg (by norm_num : (0:ℝ)≤6) hn)
  have hxL := mul_le_mul_of_nonneg_left (show E+Real.sqrt x ≤ E+Real.sqrt t+Real.sqrt x by
    linarith only [Real.sqrt_nonneg t]) (mul_nonneg (Real.sqrt_nonneg C) hl)
  linarith only [θb, ηb, ht', htL, hxL]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- The sum of the temporal and spatial estimators is bounded by graph error
and both data oscillations. After factoring out the outgoing diameter ratio,
the same coefficient applies to every forest with the prescribed shape bound. -/
theorem planeNVB_shape_uniform_estimator_efficiency (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T) (j : ℕ)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      letI := spatialH10DualRieszInnerInternal n₂ Ω
      letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
      let hf := hf₀.of_refinement_internal hI
      let g i := (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
        (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose
      let u := heatActualSolutionInternal n₂ Ω T x f
      Real.sqrt (∑ i : Fin Q.time.slabCount,
        (Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i)).val) +
        Real.sqrt (∑ i, ∑ n, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val) ≤
        C * Q.outgoingDiameterRatio * (‖heatAmbientGraphPointInternal n₂ Ω T u -
          planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ +
          Real.sqrt (∑ i, heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i)) +
          Real.sqrt (∑ i, ∑ n, Q.spatialPrismDataOscillationSq p j f i n)) := by
  obtain ⟨K,hK,spatial⟩ := planeNVB_shape_uniform_spatial_efficiency p (1+σ) (le_add_of_nonneg_right hσ.le)
  refine ⟨6+Real.sqrt K, by positivity, ?_⟩
  intro Ω r a hb hshape
  have enlarged : a.HasShapeBound (1+σ) := fun z =>
    (hshape z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ENNReal.toReal_nonneg)
  intro T Q I₀ j hI x hx f hf₀
  let := spatialH10DualRieszInnerInternal n₂ Ω
  let : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro hf g u
  let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
  let P := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  let W i := (⟨P.val i,((Q.mem_trialStageInternal_iff p k P.val).mp P.property).1 i⟩ :
    {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m,j+2<m → q.coeff m=0})
  let v := planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f
  let residual (w : HeatAmbientXFTCIntersection n₂ Ω T) := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f -
    ((show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from w.val.2.val.2) +
      (heatVariationalLaplacianInternal n₂ Ω).compLp w.val.1)
  let res := residual v
  have hv : (Q.trialStageAmbientInternal p k P).2 = v :=
    (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.2
  obtain ⟨g',hg',hθ⟩ := Q.temporalIndicatorSq_le_originalResidual p j P f hf
  have heq : g' = g := by
    funext i
    exact (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
      (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose_spec.2 _ (hg' i)
  have hη i : heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω Q.time j i (W i) f hf =
      Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i) :=
    Q.selected_temporalIndicatorSq_eq_measured I₀ j hI p x hx f hf₀ i
  change (∑ i,(heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω Q.time j i (W i) f hf).val) ≤
    9*(‖residual (Q.trialStageAmbientInternal p k P).2‖^2 +
      ∑ i,heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g' i)) at hθ
  rw [heq,hv] at hθ
  simp_rw [hη] at hθ
  have hr := (Q.originalResidual_error_bounds p j x hx f).2
  have hs := spatial a enlarged Q j x hx f
  refine sum_sqrt_estimator_le (norm_nonneg _) (norm_nonneg res)
    (Finset.sum_nonneg fun i _ => heatSlabDataOscillationInternal_nonneg ..)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun n _ => Q.spatialPrismDataOscillationSq_nonneg p j f i n)
    hK.le Q.one_le_outgoingDiameterRatio hr hθ hs

/-- Full estimator efficiency on the descendants of one initial planar forest. -/
theorem planeNVB_estimator_efficiency
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1 ≤ q}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T) (j : ℕ)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      letI := spatialH10DualRieszInnerInternal n₂ Ω
      letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
      let hf := hf₀.of_refinement_internal hI
      let g i := (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
        (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose
      let u := heatActualSolutionInternal n₂ Ω T x f
      Real.sqrt (∑ i : Fin Q.time.slabCount,
        (Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i)).val) +
        Real.sqrt (∑ i, ∑ n, (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val) ≤
        C * Q.outgoingDiameterRatio * (‖heatAmbientGraphPointInternal n₂ Ω T u -
          planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ +
          Real.sqrt (∑ i, heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i)) +
          Real.sqrt (∑ i, ∑ n, Q.spatialPrismDataOscillationSq p j f i n)) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := planeNVB_shape_uniform_estimator_efficiency p σ (zero_lt_one.trans_le hσ)
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
