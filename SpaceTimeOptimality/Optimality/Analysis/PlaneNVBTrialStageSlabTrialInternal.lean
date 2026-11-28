module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrial
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal

/-! Each slab of an arbitrary actual global trial stage has a unique
representation in the literal source space `Y_I`. Coefficient membership
is recovered on the positive physical slab, with no selected-solver input. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

/-- Actual closed-slab FE values force every coefficient into the same
active FE space, by recovery on the interior of the physical time slab. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStage_coeff_mem_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) (m : ℕ) :
    (P.val i).coeff m ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
  have hP := (Q.mem_trialStageInternal_iff p k P.val).mp P.property
  exact heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal
    (planeNVBConformingFESubmoduleInternal p (Q.spatial i)) (P.val i)
    (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ)
    (fun t ht => hP.2.1 i t ⟨ht.1.le, ht.2.le⟩) m

/-- Every actual global trial-stage slab has exactly one FE-coefficient
representation in `Y_I`, preserving the entire ambient polynomial, its
nominal degree, and its actual reduced outgoing trace. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStage_existsUnique_slabTrial_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) :
    ∃! B : planeNVBSlabFETrialInternal Q.time Q.spatial p k i,
      PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype B.val = P.val i := by
  have hP := (Q.mem_trialStageInternal_iff p k P.val).mp P.property
  let S := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let W : PolynomialModule ℝ S := .ofCoeff ℝ {
    support := (P.val i).coeff.support
    toFun := fun m => ⟨(P.val i).coeff m, Q.trialStage_coeff_mem_internal p k P i m⟩
    mem_support_toFun := by
      intro m
      rw [Finsupp.mem_support_iff]
      exact ⟨fun hn he => hn (congrArg (fun v : S => v.val) he),
        fun hn he => hn (Subtype.ext he)⟩ }
  have hW : PolynomialModule.map ℝ S.subtype W = P.val i := by
    apply PolynomialModule.coeff_injective
    ext m
    rfl
  have degree (m : ℕ) (hm : k.val < m) : W.coeff m = 0 :=
    Subtype.ext (hP.1 i m hm)
  have endpoint : (PolynomialModule.eval (Q.time.cut i.succ) W).val ∈
      planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i) := by
    have ev : (PolynomialModule.eval (Q.time.cut i.succ) W).val =
        PolynomialModule.eval (Q.time.cut i.succ) (P.val i) :=
      (PolynomialModule.eval_map ℝ S.subtype W (Q.time.cut i.succ)).symm.trans
      (congrArg (PolynomialModule.eval (Q.time.cut i.succ)) hW)
    rw [ev]
    exact hP.2.2.1 i
  refine ⟨⟨W, degree, endpoint⟩, hW, ?_⟩
  intro B hB
  apply Subtype.ext
  apply PolynomialModule.coeff_injective
  ext m
  exact congrArg (fun R : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) =>
    R.coeff m) (hB.trans hW.symm)

end SpaceTimeOptimality.Optimality
