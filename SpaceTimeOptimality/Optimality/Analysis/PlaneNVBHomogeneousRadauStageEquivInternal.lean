module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBIncomingStageInterpolationInternal

/-! Every legal tuple of physical right-Radau stages comes from one literal
planar homogeneous trial polynomial family. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem localStage_le_current
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
    Q.localRadauStageSpaceInternal p k i l ≤ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
  by_cases h : l = Fin.last (k.val-2+1)
  · simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_pos h]
    unfold planeNVBReducedSpatialInternal
    split_ifs with hi
    · exact ((planeNVBCommonCoarseningFESubmodule_le_internal p (Q.spatial i)
        (Q.spatial ⟨i.val+1,hi⟩))).1
    · exact le_rfl
  · simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_neg h,le_refl]

/-- All legal actual planar right-Radau stage tuples are attained by a literal
homogeneous trial family. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousRadauStageLinear_surjective_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Function.Surjective (Q.homogeneousRadauStageLinearInternal p k) := by
  intro s
  let last : Fin (k.val-2+2) := Fin.last (k.val-2+1)
  let prev (i : Fin Q.time.slabCount) : Fin Q.time.slabCount :=
    ⟨i.val-1,(Nat.sub_le i.val 1).trans_lt i.isLt⟩
  let left (i : Fin Q.time.slabCount) : V₂ :=
    if i.val=0 then 0 else (s (prev i) last).val
  have hright (i : Fin Q.time.slabCount) :
      (s i last).val ∈ planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i) := by
    simpa [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,last]
      using (s i last).property
  have hstage (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
      (s i l).val ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) :=
    localStage_le_current Q p k i l (s i l).property
  have hleft (i : Fin Q.time.slabCount) :
      left i ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
    by_cases hi : i.val=0
    · simpa only [left,if_pos hi] using
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).zero_mem
    · have he : (prev i).val+1=i.val := by dsimp [prev]; omega
      have hlt : (prev i).val+1<Q.time.slabCount := he ▸ i.isLt
      have hindex : (⟨(prev i).val+1,hlt⟩ : Fin Q.time.slabCount)=i := Fin.ext he
      have hinc : planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial (prev i)) ≤
          planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
        unfold planeNVBReducedSpatialInternal
        rw [dif_pos hlt]
        simpa only [hindex] using
          ((planeNVBCommonCoarseningFESubmodule_le_internal p
            (Q.spatial (prev i)) (Q.spatial ⟨(prev i).val+1,hlt⟩))).2
      simpa only [left,if_neg hi] using hinc (hright (prev i))
  let H (i : Fin Q.time.slabCount) :=
    Q.incomingRadauStage_existsUnique_internal p k i (left i)
      (fun l => (s i l).val) (hleft i) (hstage i) (hright i)
  let P (i : Fin Q.time.slabCount) : PolynomialModule ℝ V₂ := (H i).choose
  have hP (i : Fin Q.time.slabCount) := (H i).choose_spec.1
  have hmatch (i j : Fin Q.time.slabCount) (hij : i.succ=j.castSucc) :
      PolynomialModule.eval (Q.time.cut i.succ) (P i) =
        PolynomialModule.eval (Q.time.cut j.castSucc) (P j) := by
    have he : i.val+1=j.val := congrArg Fin.val hij
    have hp : prev j=i := Fin.ext (by dsimp [prev]; omega)
    have hj : j.val≠0 := by omega
    have hlast := (hP i).2.2.1 last
    rw [show Q.time.rightRadauNode i (k.val-2) last=Q.time.cut i.succ from
      Q.time.rightRadauNode_last i _] at hlast
    exact hlast.trans ((show (s i last).val=left j by
      unfold left
      rw [if_neg hj]
      exact congrArg (fun j => (s j last).val) hp.symm).trans (hP j).2.1.symm)
  have hzero : PolynomialModule.eval
      (Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc)
      (P ⟨0,Q.time.slabCount_pos⟩) = 0 := by
    simpa only [P,left,if_pos rfl] using (hP ⟨0,Q.time.slabCount_pos⟩).2.1
  let W : Q.homogeneousTrialStageInternal p k :=
    ⟨P,(Q.mem_homogeneousTrialStageInternal_iff p k P).mpr
      ⟨(fun i => (hP i).1),
       (fun i t _ => (hP i).2.2.2.1 t),
       (fun i => (hP i).2.2.2.2),hmatch,hzero⟩⟩
  refine ⟨W,?_⟩
  funext i l
  apply Subtype.ext
  exact (hP i).2.2.1 l

/-- The complete physical stage tuple uniquely determines the literal
homogeneous polynomial family. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousRadauStageLinear_injective_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Function.Injective (Q.homogeneousRadauStageLinearInternal p k) := by
  intro P R heq
  apply Subtype.ext
  funext i
  have hP := (Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property
  have hR := (Q.mem_homogeneousTrialStageInternal_iff p k R.val).mp R.property
  have hstage (j : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
      PolynomialModule.eval (Q.time.rightRadauNode j (k.val-2) l) (P.val j) =
        PolynomialModule.eval (Q.time.rightRadauNode j (k.val-2) l) (R.val j) := by
    have h := congrArg (fun f => (f j l).val) heq
    exact h
  have hleft : PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i) =
      PolynomialModule.eval (Q.time.cut i.castSucc) (R.val i) := by
    by_cases hi : i.val=0
    · have i0 : i=(⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount) := Fin.ext hi
      subst i
      exact hP.2.2.2.2.trans hR.2.2.2.2.symm
    · let prev : Fin Q.time.slabCount :=
        ⟨i.val-1,(Nat.sub_le i.val 1).trans_lt i.isLt⟩
      have he : prev.val+1=i.val := by dsimp [prev]; omega
      have hp : prev.succ=i.castSucc := Fin.ext he
      have hPm := hP.2.2.2.1 prev i hp
      have hRm := hR.2.2.2.1 prev i hp
      have hlast := hstage prev (Fin.last (k.val-2+1))
      rw [Q.time.rightRadauNode_last] at hlast
      exact hPm.symm.trans (hlast.trans hRm)
  let nodes : Fin ((k.val-2+2)+1) → ℝ :=
    Fin.cons (Q.time.cut i.castSucc) (Q.time.rightRadauNode i (k.val-2))
  have hnot : Q.time.cut i.castSucc ∉ Set.range (Q.time.rightRadauNode i (k.val-2)) := by
    rintro ⟨l,hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val-2) l).1) hl
  have hinj : Function.Injective nodes :=
    Fin.cons_injective_of_injective hnot (Q.time.rightRadauNode_injective i (k.val-2))
  apply heatPolynomialModule_eq_of_fin_nodes_internal nodes hinj
  · intro m hm
    exact hP.1 i m (by omega)
  · intro m hm
    exact hR.1 i m (by omega)
  · intro l
    cases l using Fin.cases with
    | zero => simpa only [nodes,Fin.cons_zero] using hleft
    | succ l => simpa only [nodes,Fin.cons_succ] using hstage i l

/-- Literal homogeneous planar degree-k trial families are linearly
equivalent to all legal physical right-Radau stage slots. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.homogeneousRadauStageEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.homogeneousTrialStageInternal p k ≃ₗ[ℝ]
      ((i : Fin Q.time.slabCount) →
        (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) :=
  LinearEquiv.ofBijective (Q.homogeneousRadauStageLinearInternal p k)
    ⟨Q.homogeneousRadauStageLinear_injective_internal p k,
      Q.homogeneousRadauStageLinear_surjective_internal p k⟩

end SpaceTimeOptimality.Optimality
