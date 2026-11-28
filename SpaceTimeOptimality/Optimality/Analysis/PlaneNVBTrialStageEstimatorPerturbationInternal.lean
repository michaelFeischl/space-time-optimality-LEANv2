module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageDifferenceEnergyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFullSlabIndicator
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSlabEstimatorPerturbation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Aggregation of the source slab estimator perturbation over arbitrary full
conforming trials on one mesh. The same original load is used in both terms. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The full estimator of arbitrary conforming trials is uniformly Lipschitz
in their actual global graph coordinates, without an initial-value constraint. -/
theorem planeNVB_trialStage_estimator_perturbation_internal :
    ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
      (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}),
      ∃ C : ℝ, 0 < C ∧ ∀ {T : {t : ℝ // 0 < t}} (I₀ : TimePartition T)
        (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hQ : Q.IsAdmissibleInternal Cg Cr)
        (hI : I₀.IsEqualMSectionRefinement ⟨j + 2, Nat.le_add_left 2 j⟩ Q.time)
        (P R : Q.trialStageInternal p ⟨j + 2, Nat.le_add_left 2 j⟩)
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T I₀ f),
        |Real.sqrt (∑ i : Fin Q.time.slabCount,
            (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i
              (Q.trialStage_existsUnique_slabTrial_internal p
                ⟨j + 2, Nat.le_add_left 2 j⟩ P i).choose f hf).val) -
          Real.sqrt (∑ i : Fin Q.time.slabCount,
            (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i
              (Q.trialStage_existsUnique_slabTrial_internal p
                ⟨j + 2, Nat.le_add_left 2 j⟩ R i).choose f hf).val)| ≤
          C * ‖heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
              (Q.trialStageAmbientInternal p ⟨j + 2, Nat.le_add_left 2 j⟩ P).2 -
            heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
              (Q.trialStageAmbientInternal p ⟨j + 2, Nat.le_add_left 2 j⟩ R).2‖ := by
  intro Ω r a hΩ p j Cg Cr
  obtain ⟨C, hC, slabBound⟩ := planeNVB_slab_estimator_perturbation a p j Cg Cr
  refine ⟨C, hC, ?_⟩
  intro T I₀ Q hQ hI P R f hf
  let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
  let B := fun i => (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose
  let D := fun i => (Q.trialStage_existsUnique_slabTrial_internal p k R i).choose
  let J := (spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω).comp
    (spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω)
  let E := fun i => oneDimDirichletPolynomialEnergyInternal
    (Q.time.cut i.castSucc) (Q.time.cut i.succ) J ((P - R).val i)
  let x : EuclideanSpace ℝ (Fin Q.time.slabCount) := WithLp.toLp 2
    (fun i => Real.sqrt
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (B i) f hf).val)
  let y : EuclideanSpace ℝ (Fin Q.time.slabCount) := WithLp.toLp 2
    (fun i => Real.sqrt
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (D i) f hf).val)
  have hE (i : Fin Q.time.slabCount) : 0 ≤ E i :=
    add_nonneg
      (intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le
        (fun _ _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le
        (fun _ _ => sq_nonneg _))
  have localBound (i : Fin Q.time.slabCount) : |x i - y i| ≤ C * Real.sqrt (E i) := by
    have h := slabBound I₀ Q hQ hI i (B i) (D i) f hf
    have hmap : PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype
          ((B i - D i).val) = (P - R).val i := by
      change PolynomialModule.map ℝ
          (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype
            ((B i).val - (D i).val) = P.val i - R.val i
      rw [map_sub,
        (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose_spec.1,
        (Q.trialStage_existsUnique_slabTrial_internal p k R i).choose_spec.1]
    dsimp only at h
    rw [hmap] at h
    exact h
  have localSquared (i : Fin Q.time.slabCount) : (x i - y i)^2 ≤ C^2 * E i := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (localBound i) 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (hE i)] using h
  have pooled : ‖x - y‖^2 ≤ C^2 * ∑ i, E i := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => localSquared i)
  have globalEnergy := Q.trialStage_difference_slabEnergy_le_graphNorm_sq_internal p k P R
  have bound : ‖x - y‖ ≤ C * ‖
      heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
        (Q.trialStageAmbientInternal p k P).2 -
      heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
        (Q.trialStageAmbientInternal p k R).2‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hC.le (norm_nonneg _))
    rw [mul_pow]
    exact pooled.trans (mul_le_mul_of_nonneg_left globalEnergy (sq_nonneg C))
  have hx : ‖x‖ = Real.sqrt (∑ i : Fin Q.time.slabCount,
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (B i) f hf).val) := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, Real.norm_eq_abs, sq_abs]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (B i) f hf).property
  have hy : ‖y‖ = Real.sqrt (∑ i : Fin Q.time.slabCount,
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (D i) f hf).val) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y, Real.norm_eq_abs, sq_abs]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt
      (planeNVBFEFullSlabIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (D i) f hf).property
  rw [← hx, ← hy]
  exact (abs_norm_sub_norm_le x y).trans bound

end SpaceTimeOptimality.Optimality
