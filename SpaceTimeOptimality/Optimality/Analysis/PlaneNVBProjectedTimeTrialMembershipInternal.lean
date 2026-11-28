module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal

/-! The actual whole projected Radau equation implies membership in the full
planar trial space, independently of any selected ambient-field definition. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

/-- Every solution family has the actual degree, active FE values, reduced
outgoing values and common cut traces required by the full trial space. -/
theorem mem_trialStage_of_projectedTimeEquation_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (P : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (hP : HeatPhysicalProjectedTimeEquationInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω Q.time j
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)) x f P) :
    P ∈ Q.trialStageInternal p ⟨j + 2, Nat.le_add_left 2 j⟩ := by
  obtain ⟨w, _, h⟩ := hP
  apply (Q.mem_trialStageInternal_iff p ⟨j + 2, Nat.le_add_left 2 j⟩ P).mpr
  refine ⟨fun i m hm => (h i).1.1 m hm, ?_, fun i => (h i).1.2.2.2.1, ?_⟩
  · intro i t _
    apply heatPolynomialModule_eval_mem_submodule_internal
    exact heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal _ (P i)
      _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
      (fun s hs => (h i).1.2.2.1 s ⟨hs.1, hs.2.le⟩)
  · intro i l hil
    rw [(h i).2, (h l).1.2.1, hil]

/-- The uniquely selected whole Radau polynomial is a full trial, with its
original incoming FE datum and original global load. -/
theorem selectedPolynomial_mem_trialStage_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose ∈
      Q.trialStageInternal p ⟨j + 2, Nat.le_add_left 2 j⟩ := by
  exact Q.mem_trialStage_of_projectedTimeEquation_internal p j x f _
    (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose_spec.1

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
