module

public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTemporalIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.BulkMarkingInternal

/-! The selected model solution, its physical time and prism indicators, and
their square-sum estimator for the interval case of the adaptive algorithm. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain)

/-- On each original slab, the model load pivot has a square-integrable
distributional time derivative with no continuity imposed across initial cuts. -/
def OneDimModelLoadHasInitialH1Internal : Prop := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact HeatModelLoadHasInitialH1 ⟨1, Nat.zero_lt_one⟩ domain.openDomain tEnd Q₀.time load

variable (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load)

/-- The nonnegative squared temporal indicator of the selected solver for
the manuscript's initial-slab weak-derivative assumption. -/
noncomputable def oneDimRadauModelTimeIndicatorSqInternal (i : Fin Q.val.time.slabCount) : NNReal :=
  (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q
    load u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain rootCount tEnd Q₀ load).mpr hload) i).choose

/-- Squared error indicator of the selected solution at a time-slab tag or
at an actual physical prism tag of the comparison mesh. -/
noncomputable def oneDimRadauModelLocalIndicatorSqInternal : Q.val.BulkTag → NNReal :=
  Sum.elim
    (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)
    (fun tag =>
      let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀
      let cells := (Q.val.spatial tag.1).cells
      oneDimRadauSpatialIndicatorSqInternal domain rootCount tEnd Q.val p k u tag.1
        ⟨cells.get tag.2, List.get_mem _ _⟩ load)

/-- Square root of the sum of all time and prism squared indicators of the
selected solution on the actual comparison mesh. -/
noncomputable def oneDimRadauModelEstimatorInternal : ℝ :=
  Real.sqrt (∑ a : Q.val.BulkTag,
    (oneDimRadauModelLocalIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload a).val)

/-- The squared estimator is exactly the sum over all slabs plus all spatial
cells on each slab, including repeated spatial cells on different slabs. -/
theorem oneDimRadauModelEstimatorInternal_sq :
    let η := oneDimRadauModelLocalIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)^2 =
      (∑ i : Fin Q.val.time.slabCount, (η (.inl i)).val) +
        ∑ i : Fin Q.val.time.slabCount, ∑ j : Fin (Q.val.spatial i).cells.length, (η (.inr ⟨i,j⟩)).val := by
  intro η
  change (Real.sqrt (∑ a : Q.val.BulkTag, (η a).val))^2 = _
  have hpos : 0 ≤ ∑ a : Q.val.BulkTag, (η a).val :=
    Finset.sum_nonneg (fun a _ => (η a).property)
  rw [Real.sq_sqrt hpos]
  change (∑ a : Fin Q.val.time.slabCount ⊕ (Σ i : Fin Q.val.time.slabCount, Fin (Q.val.spatial i).cells.length),
    (η a).val) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]

/-- The bulk criterion admits a marking for the physical indicators for
every allowed fraction, including one. -/
theorem oneDimRadauModelEstimatorInternal_bulk_exists (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) :
    let η := oneDimRadauModelLocalIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    ∃ M : Finset Q.val.BulkTag,
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun q => (η (.inr q)).val) θ M := by
  intro η
  exact Q.val.bulkMarking_exists _ _ θ hθ hθle (fun _ => NNReal.coe_nonneg _) (fun _ => NNReal.coe_nonneg _)

end SpaceTimeOptimality.Optimality
