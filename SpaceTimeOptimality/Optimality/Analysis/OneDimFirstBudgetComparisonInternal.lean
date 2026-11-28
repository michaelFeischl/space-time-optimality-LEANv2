module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimRadauComparisonBudgetInternal

/-! The comparison in Theorem 3.1 for a phase that succeeds at its initial
budget. The three-neighbor count applies even at a later accepted level. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SpaceTimeOptimality.Optimality

/-- An output costing at most three initial meshes already satisfies the
source instance comparison for every C>3. This includes the first-budget
branch at any positive accepted level. -/
theorem oneDimRadauInstanceComparison_firstBudget_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P f)
    (C : ℝ≥0) (hC : 3 < C) (hsize : Q.val.prismCount ≤ 3*P.prismCount) :
    ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP Q f u₀ hload) ≤
      (C : ℝ≥0∞) * oneDimRadauComparisonInfInternal domain roots tEnd p k Cgrad CrCFL P hP f u₀ hload C Q.val.prismCount := by
  have hpos : (0 : ℝ) < P.prismCount := by exact_mod_cast P.prismCount_pos
  have hs : (Q.val.prismCount : ℝ) ≤ 3*(P.prismCount : ℝ) := by exact_mod_cast hsize
  have hc : (3:ℝ) < C := hC
  have ht := hs.trans_lt (mul_lt_mul_of_pos_right hc hpos)
  have hcpos : (0 : ℝ≥0) < C := lt_trans (by norm_num) hC
  rw [oneDimRadauComparisonInfInternal_empty domain roots tEnd p k Cgrad CrCFL P hP f u₀ hload C _ ht,
    ENNReal.mul_top (by exact_mod_cast hcpos.ne')]
  exact le_top

end SpaceTimeOptimality.Optimality
