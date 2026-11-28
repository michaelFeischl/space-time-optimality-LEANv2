module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDeepTimeSubdivisionInternal

/-! Fixed-polynomial temporal reduction on arbitrary descendants of a
removed slab, using the physical spatial gradient and original load. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P U : TimePartition T) (j : ℕ)

/-- A removed parent contributes at most 1/m² of its old temporal indicator
on any set of its descendants, even after arbitrarily many subdivisions. -/
theorem heatPhysicalTemporal_removedParent_internal
    (refine : P.IsEqualMSectionRefinement ⟨j+2, by omega⟩ U)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount))
    (contained : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (removed : ∀ q, P.slab i ≠ U.slab q)
    (u : PolynomialModule ℝ (SpatialH10 n Ω))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : NNReal) (hη : IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i u f η) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    ∃ w : (q : S) → Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo (U.cut q.val.castSucc) (U.cut q.val.succ))),
      (∀ q, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal n Ω (f t))
        (U.cut q.val.castSucc) (U.cut q.val.succ) (w q)) ∧
      (∑ q : S, (‖heatPhysicalGradientDefectInternal n Ω U j q.val u‖^2 +
        heatSlabDataOscillationInternal j _ _ (U.cut_strictMono q.val.castSucc_lt_succ) (w q))) ≤
        η.val / (temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2 := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨g, hg, value⟩ := hη
  have localDerivative (q : S) := hg.existsUnique_on_subinterval
    ((Ioc_subset_Ioc_iff (U.cut_strictMono q.val.castSucc_lt_succ)).mp (contained q)).2
    (U.cut_strictMono q.val.castSucc_lt_succ)
    ((Ioc_subset_Ioc_iff (U.cut_strictMono q.val.castSucc_lt_succ)).mp (contained q)).1
  let w := fun q : S => (localDerivative q).choose
  have hw := fun q : S => (localDerivative q).choose_spec.1
  refine ⟨w, hw, ?_⟩
  have lengths (q : S) : U.slabLength q.val ≤ P.slabLength i / temporalSubdivisionCount ⟨j+2, by omega⟩ := by
    obtain ⟨l, sub, cases⟩ := P.equalMSectionRefinement_parentLength_internal U ⟨j+2, by omega⟩ refine q.val
    have eq : l = i := by
      by_contra ne
      obtain ⟨t, ht⟩ := U.slab_nonempty q.val
      exact (P.slabs_disjoint l i ne).le_bot ⟨sub ht, contained q ht⟩
    subst l
    exact cases.resolve_left (fun eq => removed q.val eq.symm)
  have defect := P.radauDefect_deep_sum_le_internal U i S contained ⟨j+2, by omega⟩ lengths
    (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) u)
  have data := P.dataOscillation_deep_sum_le_internal U i S contained ⟨j+2, by omega⟩ lengths g hg w hw
  simp only [Nat.add_sub_cancel] at defect data
  rw [Finset.sum_add_distrib, value, add_div]
  exact add_le_add defect data

/-- Retaining a physical time slab preserves its fixed-trial indicator,
including the derivative of the same original load. -/
theorem heatPhysicalTemporal_retainedParent_internal
    (i : Fin P.slabCount) (q : Fin U.slabCount) (same : U.slab q = P.slab i)
    (u : PolynomialModule ℝ (SpatialH10 n Ω))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : NNReal) (hη : IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i u f η) :
    IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q u f η := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨g, hg, value⟩ := hη
  have ends := (Ioc_eq_Ioc_iff (Or.inl (U.cut_strictMono q.castSucc_lt_succ))).mp same
  have unique := hg.existsUnique_on_subinterval ends.1.ge (U.cut_strictMono q.castSucc_lt_succ) ends.2.le
  let w := unique.choose
  have hw := unique.choose_spec.1
  refine ⟨w, hw, ?_⟩
  have data := P.dataOscillation_eq_of_unchanged_slab_internal U i q same j _ g w hg hw
  have length : U.slabLength q = P.slabLength i := by
    simp only [TimePartition.slabLength, ends.1, ends.2]
  rw [data, value]
  unfold heatPhysicalGradientDefectInternal
  rw [TimePartition.radauPolynomialDefectLpInternal_norm_sq,
    TimePartition.radauPolynomialDefectLpInternal_norm_sq, length]

end SpaceTimeOptimality.Optimality
