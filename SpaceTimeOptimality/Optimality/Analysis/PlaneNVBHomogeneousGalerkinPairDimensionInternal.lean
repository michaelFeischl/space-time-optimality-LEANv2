module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauTestPolynomialStageEquivInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousGraphTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphCoordinateLinearInternal

/-! The literal planar zero-initial trial graph and the complete physical
alternate temporal test form a finite-dimensional square pair. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The actual weak graph representation makes the linear stage embedding
unique, not merely existent: each stage has only one genuine weak field with
its slab values and zero H trace. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_linearEmbedding_existsUnique_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    ∃! L : Q.homogeneousTrialStageInternal p k →ₗ[ℝ] HeatWeakTimeGraphInternal n₂ Ω T,
      Function.Injective L ∧
      (∀ P i, (show Lp V₂ 2 μT from (L P).val) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (P.val i)) ∧
      ∀ P, heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (L P) = 0 := by
  obtain ⟨L,hL,hAE,hzero⟩ := Q.homogeneousTrialStage_linearEmbedding_internal p k
  refine ⟨L,⟨hL,hAE,hzero⟩,?_⟩
  intro M hM
  apply LinearMap.ext
  intro P
  let H := Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P
  have hMP : M P = H.choose := H.choose_spec.2 (M P) ⟨hM.2.1 P,hM.2.2 P⟩
  have hLP : L P = H.choose := H.choose_spec.2 (L P) ⟨hAE P,hzero P⟩
  exact hMP.trans hLP.symm

/-- The literal stage family and its entire genuine weak heat graph image are
linearly equivalent; membership is not restricted to selected solves. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.homogeneousStageGraphEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.homogeneousTrialStageInternal p k ≃ₗ[ℝ] Q.homogeneousGraphTrialInternal p k := by
  let L := (Q.homogeneousTrialStage_linearEmbedding_existsUnique_internal p k).choose
  have hLin := (Q.homogeneousTrialStage_linearEmbedding_existsUnique_internal p k).choose_spec.1.1
  have hAE := (Q.homogeneousTrialStage_linearEmbedding_existsUnique_internal p k).choose_spec.1.2.1
  have hzero := (Q.homogeneousTrialStage_linearEmbedding_existsUnique_internal p k).choose_spec.1.2.2
  let C := heatWeakGraphCoordinateLinearInternal n₂ Ω T
  let F : Q.homogeneousTrialStageInternal p k →ₗ[ℝ] Q.homogeneousGraphTrialInternal p k := {
    toFun := fun P => ⟨C (L P),⟨L P,⟨P,hAE P⟩,rfl⟩⟩
    map_add' := by
      intro P R
      apply Subtype.ext
      change C (L (P+R)) = C (L P) + C (L R)
      rw [map_add,map_add]
    map_smul' := by
      intro c P
      apply Subtype.ext
      change C (L (c • P)) = c • C (L P)
      rw [map_smul,map_smul] }
  apply LinearEquiv.ofBijective F
  constructor
  · intro P R h
    apply hLin
    apply heatWeakGraphCoordinateLinear_injective_internal n₂ Ω T
    exact congrArg Subtype.val h
  · intro z
    obtain ⟨v,⟨P,hP⟩,hz⟩ := z.property
    let H := Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P
    have hLP : L P = H.choose := H.choose_spec.2 (L P) ⟨hAE P,hzero P⟩
    have hV : v = H.choose := H.choose_spec.2 v
      ⟨hP,Q.homogeneousWeakTrial_trace_zero_internal p k ⟨v,⟨P,hP⟩⟩⟩
    have heq : L P = v := hLP.trans hV.symm
    refine ⟨P,Subtype.ext ?_⟩
    change C (L P) = z.val
    rw [heq]
    exact hz

/-- The actual homogeneous planar graph trial is linearly equivalent to the
full alternate Radau temporal test space, with the same active/reduced slots. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.homogeneousTrialAlternateTestEquivInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Q.homogeneousGraphTrialInternal p k ≃ₗ[ℝ]
      Q.time.radauAdjointTestSpaceInternal (E:=V₂) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) := by
  exact ((Q.homogeneousStageGraphEquivInternal p k).symm.trans
    (Q.homogeneousRadauStageEquivInternal p k)).trans
      ((Q.radauTestPolynomialStageEquivInternal p k).symm.trans
        (Q.time.radauAdjointTestFamilyEquivInternal (k.val-2)
          (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
          (fun i => planeNVBConformingFESubmoduleInternal p
            (planeNVBReducedSpatialInternal Q.time Q.spatial i))))

/-- The complete actual planar homogeneous trial and alternate temporal test
have finite equal dimension, with no dimension premise. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousGalerkinPair_finite_same_finrank_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    let W := Q.homogeneousGraphTrialInternal p k
    let D := Q.time.radauAdjointTestSpaceInternal (E:=V₂) (k.val-2)
      (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i))
    FiniteDimensional ℝ W ∧ FiniteDimensional ℝ D ∧ Module.finrank ℝ W = Module.finrank ℝ D := by
  intro W D
  letI : FiniteDimensional ℝ W := Q.homogeneousGraphTrial_finiteDimensional_internal p k
  let e := Q.homogeneousTrialAlternateTestEquivInternal p k
  exact ⟨inferInstance,e.finiteDimensional,e.finrank_eq⟩

end SpaceTimeOptimality.Optimality
