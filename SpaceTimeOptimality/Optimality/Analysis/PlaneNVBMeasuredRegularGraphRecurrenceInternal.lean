module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredRegularRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalGradientIdentityInternal

/-! The regular-load one-step planar measured-estimator recurrence, with
the sole perturbation equal to the actual selected graph-point change. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem combine_graph_perturbations (new old a Bt Bx h g : ℝ)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hle : h ≤ g)
    (bound : new ≤ a * old + Bt * h + Bx * g) :
    new ≤ a * old + (max Bt 0 + max Bx 0 + 1) * g := by
  have ht : Bt * h ≤ max Bt 0 * g :=
    (mul_le_mul_of_nonneg_right (le_max_left Bt 0) hh).trans
      (mul_le_mul_of_nonneg_left hle (le_max_right Bt 0))
  have hx : Bx * g ≤ max Bx 0 * g := mul_le_mul_of_nonneg_right (le_max_left Bx 0) hg
  have hcoeff : (max Bt 0 + max Bx 0) * g ≤ (max Bt 0 + max Bx 0 + 1) * g :=
    mul_le_mul_of_nonneg_right (by linarith) hg
  calc
    new ≤ a * old + Bt * h + Bx * g := bound
    _ ≤ a * old + max Bt 0 * g + max Bx 0 * g := add_le_add (add_le_add (le_refl (a * old)) ht) hx
    _ = a * old + (max Bt 0 + max Bx 0) * g := by ring
    _ ≤ _ := add_le_add (le_refl (a * old)) hcoeff

/-- Uniform recurrence for every source bulk marking and every constructed
nested successor. The cited spatial estimates retain their actual current-slab H¹ load
condition, derived from the original load regularity inside the measured
recurrence. Temporal reduction and its graph perturbation are proved. -/
theorem planeNVB_measuredRegularGraphRecurrence_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a₀ : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c})
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1)
    (cited : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a₀ j p Cr) :
    letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
    ∃ a B : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < B ∧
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
        (S : Finset P.BulkTagInternal),
        P.IsBulkMarkingInternal
          (fun tag => (P.measuredLocalSqInternal I₀ j hI p x hxP f hf tag).val) θ S →
        (∀ i ∈ P.time.closedTimeMarksInternal ⟨j + 2, by omega⟩ Cg
          (Finset.univ.filter (fun i => Sum.inl i ∈ S)),
          ∀ b : Fin (temporalSubdivisionCount ⟨j + 2, by omega⟩),
            ∃ q, Q.val.time.slab q = P.time.equalChildSlab i ⟨j + 2, by omega⟩ b) →
        (∀ q, ∃ i, Q.val.time.slab q ⊆ P.time.slab i ∧
          ∀ z ∈ P.markedSpatialRequestsInternal S i,
            PlaneNVBTree.isInternalAt ((Q.val.spatial q).val.refinement z.root) z.path) →
        let hQ := hI.trans (P.reachable_parent_internal Q.property.1).1
        let hxQ := P.first_fe_of_reachable_internal ⟨j + 2, by omega⟩ Q.property.1 p hxP
        (Q.val.measuredEstimatorInternal I₀ j hQ p x hxQ f hf)^2 ≤
          a * (P.measuredEstimatorInternal I₀ j hI p x hxP f hf)^2 +
          B * ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
            planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖^2 := by
  classical
  letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
  have h := planeNVB_measuredRegularRecurrence_internal Ω r a₀ j p Cr θ hθ hθle cited
  let a := h.choose_spec.choose
  let Bt := h.choose_spec.choose_spec.choose
  let Bx := h.choose_spec.choose_spec.choose_spec.choose
  have properties := h.choose_spec.choose_spec.choose_spec.choose_spec
  have ha0 : 0 ≤ a := properties.2.1
  have ha1 : a < 1 := properties.2.2.1
  have hB : 0 < max Bt 0 + max Bx 0 + 1 := by
    linarith only [le_max_right Bt 0, le_max_right Bx 0]
  refine ⟨a, max Bt 0 + max Bx 0 + 1, ha0, ha1, hB, ?_⟩
  intro T Cg P hP Q I₀ hI x hxP f hf S hbulk children realizes hQ hxQ
  have step := properties.2.2.2 Cg P hP Q I₀ hI x hxP f hf S hbulk children realizes
  let parent := step.choose
  have contained := step.choose_spec.1
  have bound := step.choose_spec.2
  have perturb := planeNVBSelected_temporalGradient_sum_le_graph_internal P.time Q.val.time P.spatial Q.val.spatial
    j p x hxP hxQ f parent contained Finset.univ
  have result := combine_graph_perturbations _ _ _ _ _ _ _
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _) perturb bound
  exact result

end SpaceTimeOptimality.Optimality
