module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicatorInternal

/-! The measured estimator is the sum of the actual full-slab indicators
of the unique global trial representing the selected Radau solution. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

/-- Pooling the canonical slab lifts of the selected full trial gives exactly
the measured estimator, with the original load and all physical prism terms. -/
theorem PlaneNVBSpaceTimeMeshV2.measuredEstimator_eq_selectedFullTrial_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j + 2, Nat.le_add_left 2 j⟩ Q.time)
    (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T I₀ f) :
    let S := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
    Q.measuredEstimatorInternal I₀ j hI p x hx f hf =
      Real.sqrt (∑ i : Fin Q.time.slabCount,
        (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i
          (Q.trialStage_existsUnique_slabTrial_internal p
            ⟨j + 2, Nat.le_add_left 2 j⟩ S i).choose f hf).val) := by
  intro S
  rw [PlaneNVBSpaceTimeMeshV2.measuredEstimatorInternal,
    Fintype.sum_sum_type, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Q.selectedFullTrial_slabLift_eq_internal p j x hx f i,
    planeNVBFEFullSlabIndicatorSq_selected_internal I₀ Q.time j hI Q.spatial p i f hf x hx]
  simp only [PlaneNVBSpaceTimeMeshV2.measuredLocalSqInternal, Sum.elim_inl, Sum.elim_inr]
  change _ + _ = _ + (∑ n : Fin (Q.spatial i).val.leafNodes.length,
    planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val
  congr 1
  exact (NNReal.coe_sum _ _).symm

end SpaceTimeOptimality.Optimality
