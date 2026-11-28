module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialStageInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleCoeffSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialConformingFEDimensionInternal

/-! Finite dimensionality of actual planar homogeneous polynomial stages. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- Every coefficient of a legal stage polynomial belongs to its actual
active planar FE submodule, including coefficients above the degree bound. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_coeff_mem_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.homogeneousTrialStageInternal p k) (i : Fin Q.time.slabCount) (m : ℕ) :
    (P.val i).coeff m ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
  let S := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  apply heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S (P.val i)
    (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ)
  · intro t ht
    exact (Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property |>.2.1 i t ⟨ht.1.le,ht.2.le⟩

/-- Actual active FE coefficient coordinates inject the homogeneous stage
space into a finite product of finite-dimensional physical FE spaces. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_finiteDimensional_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    FiniteDimensional ℝ (Q.homogeneousTrialStageInternal p k) := by
  let S (i : Fin Q.time.slabCount) := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  letI (i : Fin Q.time.slabCount) : FiniteDimensional ℝ (S i) :=
    planeNVBConformingFESubmodule_finiteDimensional_internal p (Q.spatial i)
  let F : (Q.homogeneousTrialStageInternal p k) →ₗ[ℝ]
      ((i : Fin Q.time.slabCount) → Fin (k.val + 1) → S i) := {
    toFun := fun P i m => ⟨(P.val i).coeff m.val,
      Q.homogeneousTrialStage_coeff_mem_internal p k P i m.val⟩
    map_add' := by
      intro P R
      funext i m
      apply Subtype.ext
      rfl
    map_smul' := by
      intro c P
      funext i m
      apply Subtype.ext
      rfl }
  apply FiniteDimensional.of_injective F
  intro P R he
  apply Subtype.ext
  funext i
  apply PolynomialModule.ext
  ext m
  by_cases hm : m ≤ k.val
  · have h := congrArg (fun f => (f i ⟨m,Nat.lt_succ_of_le hm⟩).val) he
    exact h
  · have hP := ((Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property).1 i m (Nat.lt_of_not_ge hm)
    have hR := ((Q.mem_homogeneousTrialStageInternal_iff p k R.val).mp R.property).1 i m (Nat.lt_of_not_ge hm)
    exact hP.trans hR.symm

end SpaceTimeOptimality.Optimality
