module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredBulkContractionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalMarkedMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialMarkedMassInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal

/-! Physical planar measured-estimator recurrence on an actual nested output.
The cited companion spatial estimates remain an explicit input. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality


/-- The actual measured square is exactly the finite sum of its local
nonnegative squared weights. This isolates the defining square-root reduction
from the dependent recurrence proof. -/
theorem PlaneNVBSpaceTimeMeshV2.measuredEstimator_sq_eq_bulkSum_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a₀ : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a₀ T)
    (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j + 2, by omega⟩ P.time)
    (p : {n : ℕ // 1 ≤ n}) (x : SpatialH10 ⟨2, by omega⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T I₀ f) :
    (P.measuredEstimatorInternal I₀ j hI p x hx f hf)^2 =
      ∑ tag : P.BulkTagInternal,
        (P.measuredLocalSqInternal I₀ j hI p x hx f hf tag).val := by
  unfold PlaneNVBSpaceTimeMeshV2.measuredEstimatorInternal
  exact Real.sq_sqrt (Finset.sum_nonneg fun tag _ => NNReal.coe_nonneg _)

private theorem twoGroup_weighted_transport
    (δ a t₀ t₁ s₀ s₁ total : ℝ)
    (ht : t₀ = t₁) (hs : s₀ = s₁)
    (h : (1 + δ) * (t₀ + s₀) ≤ a * total) :
    (1 + δ) * (t₁ + s₁) ≤ a * total := by
  simpa only [ht, hs] using h

private theorem twoGroup_add_bounds
    {δ a Bt Bx t₀ s₀ t₁ s₁ et es total : ℝ}
    (ht : t₁ ≤ (1 + δ) * t₀ + Bt * et)
    (hs : s₁ ≤ (1 + δ) * s₀ + Bx * es)
    (hw : (1 + δ) * (t₀ + s₀) ≤ a * total) :
    t₁ + s₁ ≤ a * total + Bt * et + Bx * es := by
  calc
    _ ≤ ((1 + δ) * t₀ + Bt * et) + ((1 + δ) * s₀ + Bx * es) :=
      add_le_add ht hs
    _ = (1 + δ) * (t₀ + s₀) + Bt * et + Bx * es := by ring
    _ ≤ _ := by linarith only [hw]

private theorem twoGroup_final
    {δ a Bt Bx t₀ s₀ t₁ s₁ et es total Qsq Psq : ℝ}
    (ht : t₁ ≤ (1+δ)*t₀ + Bt*et) (hs : s₁ ≤ (1+δ)*s₀ + Bx*es)
    (hw : (1+δ)*(t₀+s₀) ≤ a*total) (hq : Qsq=t₁+s₁) (hp : total=Psq) :
    Qsq ≤ a*Psq + Bt*et + Bx*es := by
  rw [hq,← hp]
  exact twoGroup_add_bounds ht hs hw

/-- Every bulk-valid marking and every realized nested planar successor obeys
the measured squared-estimator recurrence. The two perturbations are the
actual temporal gradient-polynomial changes and ambient graph-point distance. -/
theorem planeNVB_measuredRecurrence_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a₀ : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c})
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1)
    (cited : PlaneNVBCitedSpatialEstimatesInternal Ω r a₀ j p Cr) :
    letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
    ∃ δ a Bt Bx : ℝ, 0 < δ ∧ 0 ≤ a ∧ a < 1 ∧
      ∀ {T : {t : ℝ // 0 < t}} (Cg : {c : ℝ // 1 ≤ c})
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a₀ T)
        (hP : P.IsAdmissibleInternal Cg Cr)
        (Q : P.ComparisonMeshInternal ⟨j + 2, by omega⟩ Cg Cr)
        (I₀ : TimePartition T)
        (hI : I₀.IsEqualMSectionRefinement ⟨j + 2, by omega⟩ P.time)
        (x : SpatialH10 ⟨2, by omega⟩ Ω)
        (hxP : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T I₀ f)
        (S : Finset P.BulkTagInternal)
        (hbulk : P.IsBulkMarkingInternal
          (fun tag => (P.measuredLocalSqInternal I₀ j hI p x hxP f hf tag).val) θ S)
        (children : ∀ i ∈ P.time.closedTimeMarksInternal ⟨j + 2, by omega⟩ Cg
          (Finset.univ.filter (fun i => Sum.inl i ∈ S)),
          ∀ b : Fin (temporalSubdivisionCount ⟨j + 2, by omega⟩),
            ∃ q, Q.val.time.slab q = P.time.equalChildSlab i ⟨j + 2, by omega⟩ b)
        (realizes : ∀ q, ∃ i, Q.val.time.slab q ⊆ P.time.slab i ∧
          ∀ z ∈ P.markedSpatialRequestsInternal S i,
            PlaneNVBTree.isInternalAt ((Q.val.spatial q).val.refinement z.root) z.path),
      let hQ := hI.trans (P.reachable_parent_internal Q.property.1).1
      let hxQ := P.first_fe_of_reachable_internal ⟨j + 2, by omega⟩ Q.property.1 p hxP
      let u := (planeNVB_projectedTime_existsUnique_internal P.time P.spatial j p x hxP f).choose
      let v := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hxQ f).choose
      ∃ parent : Fin Q.val.time.slabCount → Fin P.time.slabCount,
        (∀ q, Q.val.time.slab q ⊆ P.time.slab (parent q)) ∧
        (Q.val.measuredEstimatorInternal I₀ j hQ p x hxQ f hf)^2 ≤
          a * (P.measuredEstimatorInternal I₀ j hI p x hxP f hf)^2 +
          Bt * (∑ q : Fin Q.val.time.slabCount,
            ‖heatPolynomialModule_evalLp_Ioc_internal _ _
              (Q.val.time.cut_strictMono q.castSucc_lt_succ)
              (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, by omega⟩ Ω)
                (v q - u (parent q)))‖^2) +
          Bx * ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
            planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖^2 := by
  classical
  letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
  have hbC := planeNVB_measuredBulkContraction_constants_internal θ hθ hθle j
  let δ := hbC.choose
  let a := hbC.choose_spec.choose
  have hb := hbC.choose_spec.choose_spec
  have hδ : 0<δ := hb.1
  have ha0 : 0≤a := hb.2.1
  have ha1 : a<1 := hb.2.2.1
  have hsC := planeNVB_citedSpatial_markedMass_internal Ω r a₀ j p Cr cited
  let Λ1 := hsC.choose
  let Λ2 := hsC.choose_spec.choose
  let Bt : ℝ := (1 + 1 / δ) *
    (Real.sqrt (4 * (j + 2 : ℝ) / (2 * (j + 2 : ℝ) - 1)))^2
  let Bx : ℝ := (1 + 1 / δ) * (Λ1^2 + Λ2^2)
  refine ⟨δ, a, Bt, Bx, hδ, ha0, ha1, ?_⟩
  intro T Cg P hP Q I₀ hI x hxP f hf S hbulk children realizes
    hQ hxQ u v
  let weight : P.BulkTagInternal → ℝ :=
    fun tag => (P.measuredLocalSqInternal I₀ j hI p x hxP f hf tag).val
  have hweighted := hb.2.2.2 P weight S
    (fun tag => NNReal.coe_nonneg _) hbulk
  have htC := P.temporal_markedMass_internal Q.val I₀ j hI Q.property.1 p x hxP f hf
    Cg S children δ hδ
  let parent := htC.choose
  have contained := htC.choose_spec.1
  have htemp := htC.choose_spec.2
  have hspace := hsC.choose_spec.choose_spec.2.2 Cg P hP Q x hxP f S realizes δ hδ
  let marked : Finset P.PrismTagInternal :=
    Finset.univ.filter (fun b => Sum.inr b ∈ S)
  let cx : ℝ := Real.sqrt (1 / 2 : ℝ)
  have hspaceWeighted :
      (∑ b : P.PrismTagInternal,
        (if Sum.inr b ∈ S then cx else 1) * weight (Sum.inr b)) =
      (∑ b ∈ markedᶜ,
        (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) +
      cx * (∑ b ∈ marked,
        (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val) := by
    let mass : P.PrismTagInternal → ℝ := fun b =>
      (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val
    have hw (b : P.PrismTagInternal) : weight (Sum.inr b) = mass b := rfl
    have hu : (∑ b ∈ markedᶜ, mass b) =
        ∑ b : P.PrismTagInternal, if b ∈ marked then 0 else mass b := by
      rw [← Finset.sum_ite_mem_eq]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : Sum.inr b ∈ S <;> simp [marked, hb]
    have hm : (∑ b ∈ marked, mass b) =
        ∑ b : P.PrismTagInternal, if b ∈ marked then mass b else 0 := by
      rw [← Finset.sum_ite_mem_eq]
    change (∑ b : P.PrismTagInternal,
      (if Sum.inr b ∈ S then cx else 1) * weight (Sum.inr b)) =
      (∑ b ∈ markedᶜ, mass b) + cx * (∑ b ∈ marked, mass b)
    rw [hu, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hw]
    have hmb : b ∈ marked ↔ Sum.inr b ∈ S := by
      simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb : Sum.inr b ∈ S
    · simp only [hmb, hb, ite_true, zero_add]
    · simp only [hmb, hb, ite_false, one_mul, mul_zero, add_zero]
  have htemporalWeighted :
      (∑ i : Fin P.time.slabCount,
        (if Sum.inl i ∈ S then
          1 / (temporalSubdivisionCount ⟨j + 2, by omega⟩ : ℝ)^2 else 1) *
          weight (Sum.inl i)) =
      ∑ i : Fin P.time.slabCount,
        (if Sum.inl i ∈ S then
          1 / (temporalSubdivisionCount ⟨j + 2, by omega⟩ : ℝ)^2 else 1) *
          (P.measuredLocalSqInternal I₀ j hI p x hxP f hf (Sum.inl i)).val := rfl
  refine ⟨parent, contained, ?_⟩
  change (Q.val.measuredEstimatorInternal I₀ j hQ p x hxQ f hf)^2 ≤
    a * (P.measuredEstimatorInternal I₀ j hI p x hxP f hf)^2 +
    Bt * (∑ q : Fin Q.val.time.slabCount,
      ‖heatPolynomialModule_evalLp_Ioc_internal _ _
        (Q.val.time.cut_strictMono q.castSucc_lt_succ)
        (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, by omega⟩ Ω)
          (v q - u (parent q)))‖^2) +
    Bx * ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
      planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖^2
  have hQsq : (Q.val.measuredEstimatorInternal I₀ j hQ p x hxQ f hf)^2 =
      (∑ q : Fin Q.val.time.slabCount,
        (Q.val.measuredLocalSqInternal I₀ j hQ p x hxQ f hf (.inl q)).val) +
      ∑ q : Q.val.PrismTagInternal,
        (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial j p x hxQ f q.1 q.2).val := by
    calc
      _ = (∑ q : Fin Q.val.time.slabCount,
          (Q.val.measuredLocalSqInternal I₀ j hQ p x hxQ f hf (.inl q)).val) +
          ∑ i : Fin Q.val.time.slabCount,
            ∑ n : Fin (Q.val.spatial i).val.leafNodes.length,
              (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial j p x hxQ f i n).val :=
        Q.val.measuredEstimator_sq_internal I₀ j hQ p x hxQ f hf
      _ = _ := by rw [Fintype.sum_sigma]
  have hPsq := (P.measuredEstimator_sq_eq_bulkSum_internal I₀ j hI p x hxP f hf).symm
  have hweighted' := twoGroup_weighted_transport δ a _ _ _ _ _
    htemporalWeighted hspaceWeighted hweighted
  change _ ≤ (1 + δ) * _ + Bt * _ at htemp
  change _ ≤ (1 + δ) * _ + Bx * _ at hspace
  have hfinal := twoGroup_final htemp hspace hweighted' hQsq hPsq
  exact hfinal
end SpaceTimeOptimality.Optimality
