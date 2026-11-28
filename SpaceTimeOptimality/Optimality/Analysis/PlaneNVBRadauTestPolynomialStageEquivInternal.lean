module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousRadauStageEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceEquivInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal

/-! The independent polynomial inputs to the actual planar alternate test
have exactly the legal physical right-Radau stage coordinates. -/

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

/-- A family of physical ordinary test polynomials evaluates linearly into
every legal active/reduced Radau stage slot. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauTestPolynomialStageLinearInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    ((i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) →ₗ[ℝ]
      ((i : Fin Q.time.slabCount) →
        (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) := by
  have hslot (x : (i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i)
      (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
      PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (x i).val ∈
        Q.localRadauStageSpaceInternal p k i l := by
    by_cases hl : l=Fin.last (k.val-2+1)
    · subst l
      simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_pos rfl]
      rw [Q.time.rightRadauNode_last]
      exact (x i).property.2.2
    · simp only [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,if_neg hl]
      exact (x i).property.2.1 _ (Q.time.rightRadauNode_mem_slab i (k.val-2) l)
  exact {
    toFun := fun x i l => ⟨PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (x i).val,
      hslot x i l⟩
    map_add' := by
      intro x y
      funext i l
      apply Subtype.ext
      exact map_add (PolynomialModule.eval _) (x i).val (y i).val
    map_smul' := by
      intro c x
      funext i l
      apply Subtype.ext
      exact map_smul (PolynomialModule.eval _) c (x i).val }

/-- All legal physical Radau slots occur uniquely as polynomial inputs to
the actual planar alternate test space. -/
theorem PlaneNVBSpaceTimeMeshV2.radauTestPolynomialStage_bijective_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Function.Bijective (Q.radauTestPolynomialStageLinearInternal p k) := by
  constructor
  · intro x y heq
    funext i
    apply Subtype.ext
    apply heatPolynomialModule_eq_of_fin_nodes_internal
      (Q.time.rightRadauNode i (k.val-2)) (Q.time.rightRadauNode_injective i (k.val-2))
    · intro m hm; exact (x i).property.1 m (by omega)
    · intro m hm; exact (y i).property.1 m (by omega)
    · intro l
      exact congrArg (fun s => (s i l).val) heq
  · intro s
    let H (i : Fin Q.time.slabCount) :=
      heatPolynomialModule_fin_nodes_existsUnique_internal
        (Q.time.rightRadauNode i (k.val-2))
        (Q.time.rightRadauNode_injective i (k.val-2))
        (fun l => (s i l).val)
    let P (i : Fin Q.time.slabCount) : PolynomialModule ℝ V₂ := (H i).choose.val
    have heval (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
        PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) (P i) = (s i l).val :=
      (H i).choose_spec.1 l
    have hcoeff (i : Fin Q.time.slabCount) (m : ℕ) :
        (P i).coeff m ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
      apply heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (Q.time.rightRadauNode i (k.val-2)) (P i)
        (Q.time.rightRadauNode_injective i (k.val-2)) (H i).choose.property
      intro l
      rw [heval]
      exact localStage_le_current Q p k i l (s i l).property
    have hactive (i : Fin Q.time.slabCount) (t : ℝ) :
        PolynomialModule.eval t (P i) ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i) :=
      heatPolynomialModule_eval_mem_submodule_internal
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i)) (P i) (hcoeff i) t
    have hright (i : Fin Q.time.slabCount) :
        PolynomialModule.eval (Q.time.cut i.succ) (P i) ∈
          planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i) := by
      rw [← Q.time.rightRadauNode_last i (k.val-2)]
      rw [heval]
      have hs := (s i (Fin.last (k.val-2+1))).property
      simpa [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal] using hs
    let W : (i : Fin Q.time.slabCount) →
        Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
          (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i := fun i =>
      ⟨P i,⟨(fun m hm => (H i).choose.property m (by omega)),
        (fun t _ => hactive i t),hright i⟩⟩
    refine ⟨W,?_⟩
    funext i l
    apply Subtype.ext
    exact heval i l

/-- Independent test polynomial families and complete legal Radau slots are
linearly equivalent on the actual planar mesh. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauTestPolynomialStageEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    ((i : Fin Q.time.slabCount) →
      Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i) ≃ₗ[ℝ]
      ((i : Fin Q.time.slabCount) →
        (l : Fin (k.val-2+2)) → Q.localRadauStageSpaceInternal p k i l) :=
  LinearEquiv.ofBijective (Q.radauTestPolynomialStageLinearInternal p k)
    (Q.radauTestPolynomialStage_bijective_internal p k)

end SpaceTimeOptimality.Optimality
