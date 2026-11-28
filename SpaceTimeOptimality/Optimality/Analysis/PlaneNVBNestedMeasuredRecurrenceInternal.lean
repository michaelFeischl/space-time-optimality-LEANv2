module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredGraphRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPositiveMarkedRefinementInternal

/-! Every positive-estimator bulk marking has a proper admissible planar
successor satisfying the uniform physical graph-norm recurrence. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The recurrence consumes the actual nested construction. Its time-child
and spatial patch realization obligations are discharged inside this proof. -/
theorem planeNVB_exists_nestedMeasuredRecurrence_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a₀ : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c})
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1)
    (cited : PlaneNVBCitedSpatialEstimatesInternal Ω r a₀ j p Cr) :
    letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
    ∃ a B : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < B ∧
      ∀ {T : {t : ℝ // 0 < t}} (Cg : {c : ℝ // 1 ≤ c})
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a₀ T)
        (hP : P.IsAdmissibleInternal Cg Cr)
        (I₀ : TimePartition T)
        (hI : I₀.IsEqualMSectionRefinement ⟨j + 2, by omega⟩ P.time)
        (x : SpatialH10 ⟨2, by omega⟩ Ω)
        (hxP : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T I₀ f)
        (pos : 0 < P.measuredEstimatorInternal I₀ j hI p x hxP f hf)
        (S : Finset P.BulkTagInternal),
        P.IsBulkMarkingInternal
          (fun tag => (P.measuredLocalSqInternal I₀ j hI p x hxP f hf tag).val) θ S →
        ∃ Q : P.ComparisonMeshInternal ⟨j + 2, by omega⟩ Cg Cr,
          Q.val ≠ P ∧
          let hQ := hI.trans (P.reachable_parent_internal Q.property.1).1
          let hxQ := P.first_fe_of_reachable_internal ⟨j + 2, by omega⟩ Q.property.1 p hxP
          (Q.val.measuredEstimatorInternal I₀ j hQ p x hxQ f hf)^2 ≤
            a * (P.measuredEstimatorInternal I₀ j hI p x hxP f hf)^2 +
            B * ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
              planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖^2 := by
  classical
  letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a₀.property.1.2.1⟩
  have h := planeNVB_measuredGraphRecurrence_internal Ω r a₀ j p Cr θ hθ hθle cited
  let a := h.choose
  let B := h.choose_spec.choose
  have bounds := h.choose_spec.choose_spec
  refine ⟨a, B, bounds.1, bounds.2.1, bounds.2.2.1, ?_⟩
  intro T Cg P hP I₀ hI x hxP f hf pos S bulk
  have nested := P.positiveMeasured_markedRefinement_internal I₀ j hI p x hxP f hf
    Cg Cr hP.1 θ hθ pos S bulk
  let Q := nested.choose
  have properties := nested.choose_spec
  let candidate : P.ComparisonMeshInternal ⟨j + 2, by omega⟩ Cg Cr :=
    ⟨Q, properties.2.1, properties.2.2.1⟩
  refine ⟨candidate, properties.1, ?_⟩
  exact bounds.2.2.2 Cg P hP candidate I₀ hI x hxP f hf S bulk
    properties.2.2.2.1 properties.2.2.2.2.2

end SpaceTimeOptimality.Optimality
