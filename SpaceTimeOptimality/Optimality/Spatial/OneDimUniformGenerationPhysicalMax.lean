module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGeneration
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorQualifies
import Mathlib.Tactic.NormNum

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem foldl_max_constant_seed (xs : List ℝ) (a : ℝ)
    (hxs : ∀ x ∈ xs, x = a) : xs.foldl max a = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = a := hxs x (by simp)
      have htail : ∀ y ∈ xs, y = a := by
        intro y hy
        exact hxs y (by simp [hy])
      simpa only [List.foldl_cons, hx, max_self] using ih htail

private theorem foldl_max_map_constant_of_ne_nil {α : Type*}
    (xs : List α) (f : α → ℝ) (a : ℝ)
    (hne : xs ≠ []) (ha : 0 ≤ a)
    (hxs : ∀ x ∈ xs, f x = a) :
    (xs.map f).foldl max 0 = a := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
      have hx : f x = a := hxs x (by simp)
      have htail : ∀ y ∈ xs, f y = a := by
        intro y hy
        exact hxs y (by simp [hy])
      simp only [List.map_cons, List.foldl_cons, hx, max_eq_right ha]
      apply foldl_max_constant_seed
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact htail z hz

/-- The maximum squared Euclidean diameter of the actual physical cells in a
uniform one-dimensional mesh is their common squared length. -/
theorem oneDimUniformGenerationMesh_physicalMaxSq_eq
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (g : ℕ) :
    ((oneDimUniformGenerationMesh domain rootCount g).cells.map fun c =>
      (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 =
        (((domain.right - domain.left) / (rootCount.val : ℝ)) /
          (2 : ℝ) ^ g) ^ 2 := by
  let M := oneDimUniformGenerationMesh domain rootCount g
  let L : ℝ := ((domain.right - domain.left) / (rootCount.val : ℝ)) /
    (2 : ℝ) ^ g
  have hroot : (0 : ℝ) < rootCount.val := by
    exact_mod_cast rootCount.property
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (div_pos (sub_pos.mpr domain.left_lt_right) hroot)
      (pow_pos (by norm_num) g)
  change (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 =
    L ^ 2
  apply foldl_max_map_constant_of_ne_nil M.cells
    (fun c => (Metric.diam c.oneDimClosedCell) ^ 2) (L ^ 2)
    M.cells_ne_nil (le_of_lt (pow_pos hL 2))
  intro c hc
  rw [c.oneDimClosedCell_diam]
  exact congrArg (fun x : ℝ => x ^ 2)
    (oneDimUniformGenerationMesh_cell_length domain rootCount g c hc)

/-- The scalar floor test is exactly the maximal squared physical-cell
diameter bound for its uniform midpoint generation. -/
theorem OneDimUniformFloor.qualifies_iff_physicalMaxSq_le
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) (q : ℕ) :
    OneDimUniformFloor.qualifies domain rootCount gStar Cgrad CrCFL s q ↔
      ((oneDimUniformGenerationMesh domain rootCount (gStar + q)).cells.map fun c =>
        (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0 ≤
          CrCFL.val * s.val / Cgrad.val := by
  rw [oneDimUniformGenerationMesh_physicalMaxSq_eq]
  rfl

end SpaceTimeOptimality.Optimality
