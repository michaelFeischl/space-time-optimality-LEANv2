module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialStageFiniteInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialFiniteNodeInterpolationLinearInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal

/-! Legal physical right-Radau coordinates of a planar homogeneous trial
polynomial family. The final stage on each slab uses the reduced FE space. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem reduced_le_current (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (i : Fin Q.time.slabCount) :
    planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i) ≤
      planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
  unfold planeNVBReducedSpatialInternal
  split_ifs with h
  · exact ((planeNVBCommonCoarseningFESubmodule_le_internal p (Q.spatial i)
      (Q.spatial ⟨i.val+1,h⟩))).1
  · exact le_rfl

/-- The outgoing physical Radau node has the true common-coarsening FE space;
all earlier nodes use the actual active FE space. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) : Submodule ℝ V₂ :=
  if l = Fin.last (k.val-2+1) then
    planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i)
  else planeNVBConformingFESubmoduleInternal p (Q.spatial i)

private theorem localStage_le_current
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
    Q.localRadauStageSpaceInternal p k i l ≤ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
  by_cases h : l = Fin.last (k.val-2+1)
  · simpa only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_pos h] using reduced_le_current Q p i
  · simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_neg h,le_refl]

/-- Physical Radau values of the literal homogeneous stage form a linear map
to the complete product of legal active/reduced stage slots. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.homogeneousRadauStageLinearInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.homogeneousTrialStageInternal p k →ₗ[ℝ]
      ((i : Fin Q.time.slabCount) →
        (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) := by
  have hmem (P : Q.homogeneousTrialStageInternal p k) (i : Fin Q.time.slabCount)
      (l : Fin (k.val-2+2)) :
      PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (P.val i) ∈
        Q.localRadauStageSpaceInternal p k i l := by
    have hP := (Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property
    by_cases h : l = Fin.last (k.val-2+1)
    · subst l
      simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_pos rfl]
      rw [Q.time.rightRadauNode_last]
      exact hP.2.2.1 i
    · simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_neg h]
      have ht := Q.time.rightRadauNode_mem_slab i (k.val-2) l
      exact hP.2.1 i _ ⟨ht.1.le,ht.2⟩
  exact {
    toFun := fun P i l => ⟨PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (P.val i),hmem P i l⟩
    map_add' := by
      intro P R
      funext i l
      apply Subtype.ext
      exact map_add (PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l)) (P.val i) (R.val i)
    map_smul' := by
      intro c P
      funext i l
      apply Subtype.ext
      exact map_smul (PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l)) c (P.val i) }

end SpaceTimeOptimality.Optimality
