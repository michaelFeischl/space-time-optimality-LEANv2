module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialTemporalEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal

/-! The measured planar estimator combines the temporal and spatial
indicators of the same recomputed Radau solution on the actual mesh. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {n : ℕ // 1≤n}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f)

/-- Local squared estimator on every time slab and every distinct
slab-triangle prism. -/
noncomputable def measuredLocalSqInternal : Q.BulkTagInternal → NNReal :=
  Sum.elim (planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ Q.time j hI Q.spatial p x hx f hf).choose.2
    (fun t => planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f t.1 t.2)

theorem measuredLocalSq_time_internal (i : Fin Q.time.slabCount) :
    let P := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    IsHeatPhysicalTemporalIndicatorSqInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω Q.time j i (P i) f
      (Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)) := by
  intro P
  let z := planeNVB_solvedTemporalIndicators_existsUnique_internal I₀ Q.time j hI Q.spatial p x hx f hf
  have hz := z.choose_spec.1
  have eq : z.choose.1=P := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose_spec.2 _ hz.1
  rw [← eq]
  exact hz.2 i

@[simp] theorem measuredLocalSq_prism_internal (i : Fin Q.time.slabCount) (n : Fin (Q.spatial i).val.leafNodes.length) :
    Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inr ⟨i,n⟩)=planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n := rfl

/-- Square root of the pooled squared indicators as used for measured acceptance. -/
noncomputable def measuredEstimatorInternal : ℝ :=
  Real.sqrt (∑ t,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf t).val)

theorem measuredEstimator_nonneg_internal : 0≤Q.measuredEstimatorInternal I₀ j hI p x hx f hf := Real.sqrt_nonneg _

theorem measuredEstimator_sq_internal :
    Q.measuredEstimatorInternal I₀ j hI p x hx f hf ^ 2 =
      (∑ i,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val)+
        ∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val := by
  rw [measuredEstimatorInternal,Real.sq_sqrt (Finset.sum_nonneg fun t _ => (Q.measuredLocalSqInternal I₀ j hI p x hx f hf t).property),
    Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

/-- A full or partial marking is accepted exactly at the requested bulk
threshold applied to the physically measured estimator. -/
theorem measuredBulk_iff_internal (θ : ℝ) (S : Finset Q.BulkTagInternal) :
    Q.IsBulkMarkingInternal (fun t => (Q.measuredLocalSqInternal I₀ j hI p x hx f hf t).val) θ S ↔
      θ*(Q.measuredEstimatorInternal I₀ j hI p x hx f hf)^2 ≤ ∑ t∈S,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf t).val := by
  rw [measuredEstimatorInternal,Real.sq_sqrt (Finset.sum_nonneg fun t _ => (Q.measuredLocalSqInternal I₀ j hI p x hx f hf t).property)]
  rfl

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
