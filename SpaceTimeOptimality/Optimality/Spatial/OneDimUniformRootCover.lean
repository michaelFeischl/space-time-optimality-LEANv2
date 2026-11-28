module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformRootProperties
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshProperties
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace SpaceTimeOptimality.Optimality

private theorem grid_cover (a step x : ℝ) (k : ℕ)
    (hx : x ∈ Set.Icc a (a + step * ((k + 1 : ℕ) : ℝ))) :
    ∃ j : Fin (k + 1),
      x ∈ Set.Icc (a + step * (j.val : ℝ))
        (a + step * ((j.val + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      simpa using hx
  | succ k ih =>
      by_cases hcut : x ≤ a + step * ((k + 1 : ℕ) : ℝ)
      · obtain ⟨j, hj⟩ := ih ⟨hx.1, hcut⟩
        exact ⟨⟨j.val, by omega⟩, by simpa using hj⟩
      · refine ⟨⟨k + 1, by omega⟩, ?_⟩
        exact ⟨le_of_lt (lt_of_not_ge hcut), by simpa [Nat.succ_eq_add_one] using hx.2⟩

/-- Every point of a parent interval lies in one of its equal-length roots. -/
theorem SpatialInterval.uniformRoots_cover (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (x : ℝ)
    (hx : x ∈ Set.Icc I.left I.right) :
    ∃ root : Fin rootCount.val,
      x ∈ Set.Icc (I.uniformRoot rootCount root).left
        (I.uniformRoot rootCount root).right := by
  let k := rootCount.val - 1
  have hnk : k + 1 = rootCount.val := by
    dsimp [k]
    omega
  have hn : (rootCount.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt rootCount.property)
  let step := (I.right - I.left) / (rootCount.val : ℝ)
  have hend : I.left + step * ((k + 1 : ℕ) : ℝ) = I.right := by
    rw [hnk]
    dsimp [step]
    field_simp
    ring
  have hgrid : x ∈ Set.Icc I.left (I.left + step * ((k + 1 : ℕ) : ℝ)) := by
    rw [hend]
    exact hx
  obtain ⟨j, hj⟩ := grid_cover I.left step x k hgrid
  let root : Fin rootCount.val := ⟨j.val, by omega⟩
  refine ⟨root, ?_⟩
  change x ∈ Set.Icc
    (I.left + (I.right - I.left) * (root.val : ℝ) / (rootCount.val : ℝ))
    (I.left + (I.right - I.left) * ((root.val + 1 : ℕ) : ℝ) / (rootCount.val : ℝ))
  convert hj using 1
  dsimp [step, root]
  ring_nf

/-- The physical cells of a finite one-dimensional forest mesh cover its domain. -/
theorem OneDimForestMesh.cells_cover
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (x : ℝ)
    (hx : x ∈ Set.Icc domain.left domain.right) :
    ∃ cell ∈ M.cells, x ∈ Set.Icc cell.left cell.right := by
  obtain ⟨root, hroot⟩ := domain.uniformRoots_cover rootCount x hx
  obtain ⟨path, hpath, hcell⟩ :=
    (OneDimForestMesh.leafPaths_cover (M.refinement root)
      (domain.uniformRoot rootCount root) x).mp hroot
  let cell := domain.oneDimForestCell rootCount root path
  refine ⟨cell, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨root, by simp, ?_⟩
    apply List.mem_map.mpr
    exact ⟨path, hpath, rfl⟩
  · exact hcell

/-- Earlier uniform roots end no later than later roots begin. -/
theorem SpatialInterval.uniformRoot_right_le_left_of_lt (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n})
    (j k : Fin rootCount.val) (hjk : j < k) :
    (I.uniformRoot rootCount j).right ≤
      (I.uniformRoot rootCount k).left := by
  let step := (I.right - I.left) / (rootCount.val : ℝ)
  have hn : (0 : ℝ) < rootCount.val := by exact_mod_cast rootCount.property
  have hstep : 0 ≤ step :=
    le_of_lt (div_pos (sub_pos.mpr I.left_lt_right) hn)
  have hnat : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hjk)
  calc
    (I.uniformRoot rootCount j).right =
        I.left + step * ((j.val + 1 : ℕ) : ℝ) := by
          dsimp [SpatialInterval.uniformRoot, step]
          ring
    _ ≤ I.left + step * (k.val : ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hnat hstep) I.left
    _ = (I.uniformRoot rootCount k).left := by
      dsimp [SpatialInterval.uniformRoot, step]
      ring

/-- Distinct uniform root intervals have disjoint open interiors. -/
theorem SpatialInterval.uniformRoots_interior_disjoint (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n})
    (j k : Fin rootCount.val) (hjk : j ≠ k) (x : ℝ)
    (hxj : x ∈ Set.Ioo (I.uniformRoot rootCount j).left
      (I.uniformRoot rootCount j).right)
    (hxk : x ∈ Set.Ioo (I.uniformRoot rootCount k).left
      (I.uniformRoot rootCount k).right) : False := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have hbound := I.uniformRoot_right_le_left_of_lt rootCount j k hlt
    exact not_lt_of_ge (le_trans hbound (le_of_lt hxk.1)) hxj.2
  · exact hjk heq
  · have hbound := I.uniformRoot_right_le_left_of_lt rootCount k j hgt
    exact not_lt_of_ge (le_trans hbound (le_of_lt hxj.1)) hxk.2

end SpaceTimeOptimality.Optimality
