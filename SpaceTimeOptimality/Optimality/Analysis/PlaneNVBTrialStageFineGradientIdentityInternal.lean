module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientCharacterization
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageGradientInternal

/-! The spatial search and temporal catalog use the same canonical full-trial
field of the whole selected Radau solution. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Identify the globally characterized fine gradient with the physical
continuous gradient of the actual canonical trial-field value. -/
theorem PlaneNVBSpaceTimeMeshV2.fineGradient_eq_trialStageGradient_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
    let P := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    let trial : Q.trialStageInternal p k :=
      ⟨P, Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let u := (Q.trialStageAmbientInternal p k trial).2.val.1
    planeNVBSearchCellFineGradientInternal Q.time Q.spatial j p x hx f =
      (heatSpatialGradientCLM_internal ⟨2, Nat.zero_lt_succ 1⟩ Ω).compLp u := by
  intro k P trial u
  symm
  apply (planeNVBSearchCellFineGradient_eq_iff Q.time Q.spatial j p x hx f _).mpr
  intro i
  exact Q.trialStageAmbient_gradient_slab_internal p k trial i

end SpaceTimeOptimality.Optimality
