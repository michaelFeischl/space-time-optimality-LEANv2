module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshDisjoint
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace SpaceTimeOptimality.Optimality

/-- Every uniform root interval lies inside its parent domain. -/
theorem SpatialInterval.uniformRoot_inside (I : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (root : Fin rootCount.val) :
    I.left ≤ (I.uniformRoot rootCount root).left ∧
      (I.uniformRoot rootCount root).right ≤ I.right := by
  let step := (I.right - I.left) / (rootCount.val : ℝ)
  have hnPos : (0 : ℝ) < rootCount.val := by
    exact_mod_cast rootCount.property
  have hn : (rootCount.val : ℝ) ≠ 0 := ne_of_gt hnPos
  have hstep : 0 ≤ step :=
    le_of_lt (div_pos (sub_pos.mpr I.left_lt_right) hnPos)
  have hlast : ((root.val + 1 : ℕ) : ℝ) ≤ (rootCount.val : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr root.isLt)
  constructor
  · calc
      I.left ≤ I.left + step * (root.val : ℝ) :=
        le_add_of_nonneg_right (mul_nonneg hstep (Nat.cast_nonneg _))
      _ = (I.uniformRoot rootCount root).left := by
        dsimp [step, SpatialInterval.uniformRoot]
        ring
  · calc
      (I.uniformRoot rootCount root).right =
          I.left + step * ((root.val + 1 : ℕ) : ℝ) := by
        dsimp [step, SpatialInterval.uniformRoot]
        ring
      _ ≤ I.left + step * (rootCount.val : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlast hstep) I.left
      _ = I.right := by
        dsimp [step]
        field_simp
        ring

/-- A full binary tree enumerates each leaf path exactly once. -/
theorem OneDimForestMesh.leafPaths_nodup (tree : BinaryTree Unit) :
    (OneDimForestMesh.cells.leafPaths tree).Nodup := by
  induction tree with
  | nil => simp [OneDimForestMesh.cells.leafPaths]
  | node _ left right ihLeft ihRight =>
      simp only [OneDimForestMesh.cells.leafPaths]
      apply List.Nodup.append
      · exact ihLeft.map (fun p q h => (List.cons.inj h).2)
      · exact ihRight.map (fun p q h => (List.cons.inj h).2)
      · intro path hleft hright
        obtain ⟨p, _, hp⟩ := List.mem_map.mp hleft
        obtain ⟨q, _, hq⟩ := List.mem_map.mp hright
        cases hp.trans hq.symm

private theorem interval_midpoint_mem_interior (I : SpatialInterval) :
    (I.left + I.right) / 2 ∈ Set.Ioo I.left I.right := by
  constructor <;> linarith [I.left_lt_right]

/-- The physical cell list contains no repeated interval. -/
theorem OneDimForestMesh.cells_nodup
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : M.cells.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro root _
    apply List.Nodup.map_on
    · intro p hp q hq hEq
      by_contra hpq
      let cell := domain.oneDimForestCell rootCount root p
      let x := (cell.left + cell.right) / 2
      have hx : x ∈ Set.Ioo cell.left cell.right :=
        interval_midpoint_mem_interior cell
      have hxq : x ∈ Set.Ioo
          (domain.oneDimForestCell rootCount root q).left
          (domain.oneDimForestCell rootCount root q).right := by
        simpa [cell, hEq] using hx
      exact OneDimForestMesh.leafPaths_interior_disjoint
        (M.refinement root) (domain.uniformRoot rootCount root)
        p q hp hq hpq x hx hxq
    · exact OneDimForestMesh.leafPaths_nodup _
  · apply (List.nodup_finRange rootCount.val).imp
    intro root₁ root₂ hne cell hmem₁ hmem₂
    obtain ⟨p, hp, hpEq⟩ := List.mem_map.mp hmem₁
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hmem₂
    let x := (cell.left + cell.right) / 2
    have hx : x ∈ Set.Ioo cell.left cell.right :=
      interval_midpoint_mem_interior cell
    have hx₁ : x ∈ Set.Ioo
        (domain.oneDimForestCell rootCount root₁ p).left
        (domain.oneDimForestCell rootCount root₁ p).right := by
      simpa [hpEq] using hx
    have hx₂ : x ∈ Set.Ioo
        (domain.oneDimForestCell rootCount root₂ q).left
        (domain.oneDimForestCell rootCount root₂ q).right := by
      simpa [hqEq] using hx
    have hinside₁ := (domain.uniformRoot rootCount root₁).dyadicDescendant_inside p
    have hinside₂ := (domain.uniformRoot rootCount root₂).dyadicDescendant_inside q
    have hroot₁ : x ∈ Set.Ioo
        (domain.uniformRoot rootCount root₁).left
        (domain.uniformRoot rootCount root₁).right :=
      ⟨lt_of_le_of_lt hinside₁.1 hx₁.1,
        lt_of_lt_of_le hx₁.2 hinside₁.2⟩
    have hroot₂ : x ∈ Set.Ioo
        (domain.uniformRoot rootCount root₂).left
        (domain.uniformRoot rootCount root₂).right :=
      ⟨lt_of_le_of_lt hinside₂.1 hx₂.1,
        lt_of_lt_of_le hx₂.2 hinside₂.2⟩
    exact domain.uniformRoots_interior_disjoint
      rootCount root₁ root₂ hne x hroot₁ hroot₂

/-- Every listed physical leaf cell lies inside the parent domain. -/
theorem OneDimForestMesh.cell_inside
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (cell : SpatialInterval)
    (hcell : cell ∈ M.cells) :
    domain.left ≤ cell.left ∧ cell.right ≤ domain.right := by
  obtain ⟨root, _, hroot⟩ := List.mem_flatMap.mp hcell
  obtain ⟨path, _, hpath⟩ := List.mem_map.mp hroot
  subst cell
  have hRoot := domain.uniformRoot_inside rootCount root
  have hDesc := (domain.uniformRoot rootCount root).dyadicDescendant_inside path
  exact ⟨le_trans hRoot.1 hDesc.1, le_trans hDesc.2 hRoot.2⟩

/-- The physical leaf cells cover exactly the closed parent domain. -/
theorem OneDimForestMesh.cells_cover_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (x : ℝ) :
    x ∈ Set.Icc domain.left domain.right ↔
      ∃ cell ∈ M.cells, x ∈ Set.Icc cell.left cell.right := by
  constructor
  · exact M.cells_cover x
  · rintro ⟨cell, hcell, hx⟩
    have hinside := M.cell_inside cell hcell
    exact ⟨le_trans hinside.1 hx.1, le_trans hx.2 hinside.2⟩

/-- Distinct closed cells can meet only at a shared endpoint. -/
theorem OneDimForestMesh.cells_intersection_endpoint
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (c d : SpatialInterval) (hc : c ∈ M.cells) (hd : d ∈ M.cells)
    (hcd : c ≠ d) (x : ℝ)
    (hxc : x ∈ Set.Icc c.left c.right)
    (hxd : x ∈ Set.Icc d.left d.right) :
    (c.right = d.left ∧ x = c.right) ∨
      (d.right = c.left ∧ x = d.right) := by
  have hdisj : Disjoint (Set.Ioo c.left c.right)
      (Set.Ioo d.left d.right) :=
    Set.disjoint_left.mpr fun y hyc hyd =>
      M.cells_interior_disjoint c d hc hd hcd y hyc hyd
  have hsep : min c.right d.right ≤ max c.left d.left :=
    Set.Ioo_disjoint_Ioo.mp hdisj
  rcases le_total c.left d.left with hleft | hleft
  · rw [max_eq_right hleft] at hsep
    rcases le_total c.right d.right with hright | hright
    · rw [min_eq_left hright] at hsep
      left
      constructor <;> linarith [hxc.1, hxc.2, hxd.1, hxd.2]
    · rw [min_eq_right hright] at hsep
      exfalso
      linarith [d.left_lt_right]
  · rw [max_eq_left hleft] at hsep
    rcases le_total d.right c.right with hright | hright
    · rw [min_eq_right hright] at hsep
      right
      constructor <;> linarith [hxc.1, hxc.2, hxd.1, hxd.2]
    · rw [min_eq_left hright] at hsep
      exfalso
      linarith [c.left_lt_right]

/-- The finite partition facts for any ungraded one-dimensional forest mesh. -/
theorem OneDimForestMesh.finite_partition
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.cells ≠ [] ∧ M.cells.Nodup ∧
    (∀ x : ℝ, x ∈ Set.Icc domain.left domain.right ↔
      ∃ cell ∈ M.cells, x ∈ Set.Icc cell.left cell.right) ∧
    (∀ cell ∈ M.cells, cell.left < cell.right) ∧
    (∀ c ∈ M.cells, ∀ d ∈ M.cells, c ≠ d →
      ∀ x : ℝ, x ∈ Set.Ioo c.left c.right →
        x ∈ Set.Ioo d.left d.right → False) ∧
    (∀ c ∈ M.cells, ∀ d ∈ M.cells, c ≠ d →
      ∀ x : ℝ, x ∈ Set.Icc c.left c.right →
        x ∈ Set.Icc d.left d.right →
          (c.right = d.left ∧ x = c.right) ∨
            (d.right = c.left ∧ x = d.right)) := by
  exact ⟨M.cells_ne_nil, M.cells_nodup, M.cells_cover_iff,
    (fun cell _ => cell.left_lt_right),
    (fun c hc d hd hcd x hxc hxd =>
      M.cells_interior_disjoint c d hc hd hcd x hxc hxd),
    (fun c hc d hd hcd x hxc hxd =>
      M.cells_intersection_endpoint c d hc hd hcd x hxc hxd)⟩

end SpaceTimeOptimality.Optimality
