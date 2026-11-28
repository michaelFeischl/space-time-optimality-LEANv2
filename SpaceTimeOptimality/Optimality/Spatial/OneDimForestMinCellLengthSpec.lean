module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMinCellLength
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality

private theorem foldl_min_pos (lengths : List ℝ) (seed : ℝ)
    (hseed : 0 < seed) (hlengths : ∀ x ∈ lengths, 0 < x) :
    0 < lengths.foldl min seed := by
  induction lengths generalizing seed with
  | nil => simpa using hseed
  | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih (min seed x) (lt_min hseed (hlengths x (by simp)))
      intro y hy
      exact hlengths y (by simp [hy])

private theorem foldl_min_le_seed (lengths : List ℝ) (seed : ℝ) :
    lengths.foldl min seed ≤ seed := by
  induction lengths generalizing seed with
  | nil => simp
  | cons x xs ih =>
      simpa only [List.foldl_cons] using
        (le_trans (ih (min seed x)) (min_le_left seed x))

private theorem foldl_min_le_mem (lengths : List ℝ) (seed x : ℝ)
    (hx : x ∈ lengths) : lengths.foldl min seed ≤ x := by
  induction lengths generalizing seed with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (foldl_min_le_seed ys (min seed x)) (min_le_right seed x)
      · exact ih (min seed y) hx'

private theorem foldl_min_eq_seed_or_mem (lengths : List ℝ) (seed : ℝ) :
    lengths.foldl min seed = seed ∨
      ∃ x ∈ lengths, lengths.foldl min seed = x := by
  induction lengths generalizing seed with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases ih (min seed x) with hseed | ⟨y, hy, heq⟩
      · rcases le_total seed x with hle | hle
        · rw [min_eq_left hle] at hseed ⊢
          exact Or.inl hseed
        · rw [min_eq_right hle] at hseed ⊢
          exact Or.inr ⟨x, List.mem_cons_self, hseed⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, heq⟩

/-- The actual physical cell list of a forest mesh is nonempty. -/
theorem OneDimForestMesh.minCellLength_cells_ne_nil
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : M.cells ≠ [] :=
  M.cells_ne_nil

/-- The folded fixed-mesh minimum is strictly positive. -/
theorem OneDimForestMesh.minCellLength_pos
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : 0 < M.minCellLength := by
  unfold OneDimForestMesh.minCellLength
  apply foldl_min_pos _ _ (sub_pos.mpr domain.left_lt_right)
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact sub_pos.mpr c.left_lt_right

/-- The folded minimum is no larger than any listed physical cell length. -/
theorem OneDimForestMesh.minCellLength_le_cellLength
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (c : SpatialInterval) (hc : c ∈ M.cells) :
    M.minCellLength ≤ c.right - c.left := by
  unfold OneDimForestMesh.minCellLength
  exact foldl_min_le_mem _ _ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- The folded minimum is attained by an actual physical leaf cell. -/
theorem OneDimForestMesh.exists_cell_minCellLength
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    ∃ c ∈ M.cells, M.minCellLength = c.right - c.left := by
  have hnonempty := M.cells_ne_nil
  cases hcells : M.cells with
  | nil => exact False.elim (hnonempty hcells)
  | cons first rest =>
      have hfirst : first ∈ M.cells := hcells ▸ List.mem_cons_self
      have hfirst_le_parent :
          first.right - first.left ≤ domain.right - domain.left := by
        have hinside := M.cell_inside first hfirst
        linarith
      have hchoice := foldl_min_eq_seed_or_mem
        (M.cells.map fun c => c.right - c.left) (domain.right - domain.left)
      change M.minCellLength = domain.right - domain.left ∨
        ∃ x ∈ M.cells.map (fun c => c.right - c.left), M.minCellLength = x at hchoice
      rcases hchoice with hseed | ⟨x, hx, heq⟩
      · refine ⟨first, ?_, ?_⟩
        · simpa only [hcells] using hfirst
        have hle := M.minCellLength_le_cellLength first hfirst
        linarith
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact ⟨c, by simpa only [hcells] using hc, heq⟩

end SpaceTimeOptimality.Optimality
