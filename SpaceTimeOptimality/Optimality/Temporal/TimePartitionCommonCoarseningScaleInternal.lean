module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningGridInternal
import Mathlib.Tactic

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Rescale an m-adic node address to the unit grid at a deeper generation. -/
theorem madic_address_scale_internal (m d e r : ℕ)
    (hm : 0 < m) (hde : d ≤ e) (L : ℝ) :
    ((r : ℝ) / (m : ℝ) ^ d) * L =
      (((r * m ^ (e - d) : ℕ) : ℝ)) * (L / (m : ℝ) ^ e) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hdR : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ hmR
  have hsR : (m : ℝ) ^ (e - d) ≠ 0 := pow_ne_zero _ hmR
  have hp : (m : ℝ) ^ e = (m : ℝ) ^ d * (m : ℝ) ^ (e - d) := by
    conv_lhs => rw [show e = d + (e - d) by omega, pow_add]
  rw [hp]
  push_cast
  field_simp

end SpaceTimeOptimality.Optimality.TimePartition
