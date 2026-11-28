module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAcceptedBudgetInternal

/-! The first-budget comparison with the physical planar patch-count factor. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ)
    (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (p : {t : ℕ // 1 ≤ t}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P.time f)

/-- A first-budget size bound with the physical patch factor makes the full
comparison class empty when `C > 3 * Λ`. The left side is the actual measured
estimator, including when it is zero. -/
theorem measuredComparison_firstBudget_with_patchFactor_internal
    (U : ComparisonMeshInternal (Subtype.mk (j + 2) (Nat.le_add_left 2 j)) Cg Cr P)
    (Λ C : NNReal) (hC : 3 * Λ < C)
    (size : (U.val.prismCount : NNReal) ≤ 3 * Λ * P.prismCount) :
    P.comparisonEstimatorInternal j Cg Cr p x hx f hf U ≤
      (C : ENNReal) * P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C
        U.val.prismCount := by
  have initial_pos : 0 < (P.prismCount : ℝ) := by
    exact_mod_cast P.prismCount_pos_internal
  have size_real : (U.val.prismCount : ℝ) ≤ 3 * (Λ : ℝ) * P.prismCount := by
    exact_mod_cast size
  have factor_real : 3 * (Λ : ℝ) < (C : ℝ) := by
    exact_mod_cast hC
  have small : (U.val.prismCount : ℝ) < (C : ℝ) * P.prismCount :=
    size_real.trans_lt (mul_lt_mul_of_pos_right factor_real initial_pos)
  have positive : 0 < C := lt_of_le_of_lt (show 0 ≤ 3 * Λ from zero_le) hC
  unfold bestMeasuredEstimatorInternal
  rw [P.comparison_empty_of_small_budget_internal _ Cg Cr C C.property _ small,
    image_empty, sInf_empty, ENNReal.mul_top (by exact_mod_cast positive.ne')]
  exact le_top

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
