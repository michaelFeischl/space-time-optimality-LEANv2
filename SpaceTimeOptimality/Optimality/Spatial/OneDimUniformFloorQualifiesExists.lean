module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorQualifies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- Every positive time length admits a sufficiently fine uniform generation. -/
theorem qualifies_exists
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) :
    ∃ q : ℕ, qualifies domain rootCount gStar Cgrad CrCFL s q := by
  let B : ℝ := (domain.right - domain.left) / (rootCount.val : ℝ)
  let T : ℝ := CrCFL.val * s.val / Cgrad.val
  have hB : 0 < B := by
    exact div_pos (sub_pos.mpr domain.left_lt_right)
      (by exact_mod_cast rootCount.property)
  have hT : 0 < T := by
    exact div_pos (mul_pos CrCFL.property s.property)
      (lt_of_lt_of_le zero_lt_one Cgrad.property)
  have hbase : 0 < (B / (2 : ℝ) ^ gStar) ^ 2 := by positivity
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one
    (div_pos hT hbase) (show (1 / 4 : ℝ) < 1 by norm_num)
  refine ⟨q, ?_⟩
  change (B / (2 : ℝ) ^ (gStar + q)) ^ 2 ≤ T
  have heq : (B / (2 : ℝ) ^ (gStar + q)) ^ 2 =
      (B / (2 : ℝ) ^ gStar) ^ 2 * (1 / 4 : ℝ) ^ q := by
    have hquarter : (1 / 4 : ℝ) ^ q = ((2 : ℝ)⁻¹) ^ (q * 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num,
        ← pow_mul, Nat.mul_comm 2 q]
    rw [pow_add]
    rw [hquarter]
    ring_nf
    norm_num
  rw [heq]
  have := mul_lt_mul_of_pos_left hq hbase
  have hcancel : (B / (2 : ℝ) ^ gStar) ^ 2 *
      (T / (B / (2 : ℝ) ^ gStar) ^ 2) = T := by
    exact mul_div_cancel₀ T (ne_of_gt hbase)
  rw [hcancel] at this
  exact this.le

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
