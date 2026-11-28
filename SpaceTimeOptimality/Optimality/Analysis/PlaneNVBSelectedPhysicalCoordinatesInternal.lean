module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedFullGalerkinInternal

/-! Identification of the source energy coordinates of the selected planar Radau solution. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVB_selected_trial_eq_cited_ambient_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
    let B := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    let trial : Q.trialStageInternal p k :=
      ⟨B, Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    (Q.trialStageAmbientInternal p k trial).2 =
      planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f := by
  intro k B trial
  obtain ⟨v,⟨poly,ambient⟩,_⟩ := Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f
  have same : v=trial := Subtype.ext poly
  exact same ▸ ambient

/-- The actual discrete solution has its physical derivative, value and prescribed initial trace. -/
theorem planeNVB_selected_physical_coordinates_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (x : SpatialH10 ⟨2,by decide⟩ Ω) (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    let trial : Q.trialStageInternal p k := ⟨poly,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let U := (Q.trialStageAmbientInternal p k trial).2
    (WithLp.toLp 2 (WithLp.toLp 2 (U.val.2.val.2,U.val.1),x.value.val) :
      HeatAmbientGraphCoordinatesInternal ⟨2,by decide⟩ Ω T)=planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f := by
  intro k poly trial U
  have eq : U=planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f :=
    planeNVB_selected_trial_eq_cited_ambient_internal Q p j x hx f
  rw [eq,←planeNVBSelectedAmbient_initialTrace_internal Q.time Q.spatial j p x hx f]
  rfl

end SpaceTimeOptimality.Optimality
