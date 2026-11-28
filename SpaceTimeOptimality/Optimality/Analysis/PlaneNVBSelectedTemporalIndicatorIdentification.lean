module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicatorValue
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadRefinementInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalCompatibilityInternal

/-! Identification of the selected temporal indicator on a refined physical slab. -/

public section

open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- The physical indicator of the selected slab polynomial equals the
algorithm's temporal entry for the same original load and initial partition. -/
theorem PlaneNVBSpaceTimeMeshV2.selected_temporalIndicatorSq_eq_measured
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T)
    (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 n₂ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f) (i : Fin Q.time.slabCount) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let P := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
    let W := (⟨P.val i,((Q.mem_trialStageInternal_iff p k P.val).mp P.property).1 i⟩ :
      {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m,j+2<m → q.coeff m=0})
    heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω Q.time j i W f (hf₀.of_refinement_internal hI) =
        Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i) := by
  intro k P W
  symm
  apply (heatPhysicalSourceTemporalIndicatorSq_existsUnique n₂ Ω Q.time j i W f
    (hf₀.of_refinement_internal hI)).choose_spec.2
  apply (isHeatPhysicalSourceTemporalIndicatorSq_iff_algebraic_internal n₂ Ω Q.time j i W f _).mpr
  have he := Q.measuredLocalSq_time_internal I₀ j hI p x hx f hf₀ i
  have hp : P.val i = (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose i :=
    congrFun (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.1 i
  change IsHeatPhysicalTemporalIndicatorSqInternal _ _ _ _ i (P.val i) _ _
  rw [hp]
  exact he

end SpaceTimeOptimality.Optimality
