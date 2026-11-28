module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformRoot
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace SpaceTimeOptimality.Optimality

/-- The first uniform root begins at the parent interval's left endpoint. -/
theorem SpatialInterval.uniformRoot_first_left (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) :
    (I.uniformRoot rootCount ⟨0, rootCount.property⟩).left = I.left := by
  simp [SpatialInterval.uniformRoot]

/-- The last uniform root ends at the parent interval's right endpoint. -/
theorem SpatialInterval.uniformRoot_right_of_last (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (j : Fin rootCount.val)
    (hLast : j.val + 1 = rootCount.val) :
    (I.uniformRoot rootCount j).right = I.right := by
  have hn : (rootCount.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt rootCount.property)
  simp only [SpatialInterval.uniformRoot, hLast]
  field_simp
  ring

/-- Consecutive uniform roots share their endpoint. -/
theorem SpatialInterval.uniformRoot_right_eq_next_left (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (j : Fin rootCount.val)
    (hNext : j.val + 1 < rootCount.val) :
    (I.uniformRoot rootCount j).right =
      (I.uniformRoot rootCount ⟨j.val + 1, hNext⟩).left := by
  rfl

/-- Every uniform root has the same length, one `rootCount`-th of the parent. -/
theorem SpatialInterval.uniformRoot_length (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (j : Fin rootCount.val) :
    (I.uniformRoot rootCount j).right - (I.uniformRoot rootCount j).left =
      (I.right - I.left) / (rootCount.val : ℝ) := by
  simp only [SpatialInterval.uniformRoot, Nat.cast_add, Nat.cast_one]
  ring

end SpaceTimeOptimality.Optimality
