module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphCoordinateLinearInternal

/-! An injective linear realization of every homogeneous planar stage in
the genuine weak heat space, with the actual initial H trace zero. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The family-to-field realization is genuinely linear and injective, with
the complete physical value and zero-trace characterization. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_linearEmbedding_internal
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m}) :
    ∃ L : Q.homogeneousTrialStageInternal p k →ₗ[ℝ] HeatWeakTimeGraphInternal n₂ Ω T,
      Function.Injective L ∧
      (∀ P i, (show Lp V₂ 2 μT from (L P).val) =ᵐ[volume.restrict (Q.time.slab i)]
        fun t => PolynomialModule.eval t (P.val i)) ∧
      ∀ P, heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (L P) = 0 := by
  classical
  let F (P : Q.homogeneousTrialStageInternal p k) :=
    (Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P).choose
  have hF (P : Q.homogeneousTrialStageInternal p k) :=
    (Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P).choose_spec.1
  have hμ (i : Fin Q.time.slabCount) : volume.restrict (Q.time.slab i) ≤ μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
    exact heatTimeSlabMeasure_le_global_internal T Q.time i
  have hadd (P R : Q.homogeneousTrialStageInternal p k) : F (P + R) = F P + F R := by
    symm
    apply (Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k (P + R)).choose_spec.2
    refine ⟨?_, ?_⟩
    · intro i
      filter_upwards [(Lp.coeFn_add (show Lp V₂ 2 μT from (F P).val)
          (show Lp V₂ 2 μT from (F R).val)).filter_mono (ae_mono (hμ i)),
        (hF P).1 i, (hF R).1 i] with t he hp hr
      change ((show Lp V₂ 2 μT from (F P).val) +
        (show Lp V₂ 2 μT from (F R).val)) t = PolynomialModule.eval t (P.val i + R.val i)
      exact he.trans ((congrArg₂ (· + ·) hp hr).trans
        (map_add (PolynomialModule.eval t) (P.val i) (R.val i)).symm)
    · rw [map_add, (hF P).2, (hF R).2, zero_add]
  have hsmul (c : ℝ) (P : Q.homogeneousTrialStageInternal p k) : F (c • P) = c • F P := by
    symm
    apply (Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k (c • P)).choose_spec.2
    refine ⟨?_, ?_⟩
    · intro i
      filter_upwards [(Lp.coeFn_smul c (show Lp V₂ 2 μT from (F P).val)).filter_mono
          (ae_mono (hμ i)), (hF P).1 i] with t he hp
      change (c • (show Lp V₂ 2 μT from (F P).val)) t = PolynomialModule.eval t (c • P.val i)
      exact he.trans ((congrArg (c • ·) hp).trans
        (map_smul (PolynomialModule.eval t) c (P.val i)).symm)
    · rw [map_smul, (hF P).2, smul_zero]
  let L : Q.homogeneousTrialStageInternal p k →ₗ[ℝ] HeatWeakTimeGraphInternal n₂ Ω T :=
    { toFun := F, map_add' := hadd, map_smul' := hsmul }
  refine ⟨L, ?_, fun P => (hF P).1, fun P => (hF P).2⟩
  intro P R h
  have hv : (F P).val = (F R).val := congrArg Subtype.val h
  apply Subtype.ext
  apply Q.time.planeNVBPolynomialFamily_unique_of_value_internal
    (show Lp V₂ 2 μT from (F P).val) P.val R.val (hF P).1
  intro i
  rw [hv]
  exact (hF R).1 i

end SpaceTimeOptimality.Optimality
