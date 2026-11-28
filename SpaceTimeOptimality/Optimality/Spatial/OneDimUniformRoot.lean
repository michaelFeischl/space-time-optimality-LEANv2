module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval
public import Mathlib.Data.Fin.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The `j`-th equal-length root interval in a uniform partition of `I`. -/
@[expose] noncomputable def SpatialInterval.uniformRoot (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (j : Fin rootCount.val) : SpatialInterval where
  left := I.left + (I.right - I.left) * (j.val : ℝ) / (rootCount.val : ℝ)
  right := I.left + (I.right - I.left) * ((j.val + 1 : ℕ) : ℝ) / (rootCount.val : ℝ)
  left_lt_right := by
    have hn : (0 : ℝ) < rootCount.val := by exact_mod_cast rootCount.property
    have hlen : (0 : ℝ) < I.right - I.left := sub_pos.mpr I.left_lt_right
    have hj : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self j.val
    exact add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hj hlen) hn) I.left

end SpaceTimeOptimality.Optimality
