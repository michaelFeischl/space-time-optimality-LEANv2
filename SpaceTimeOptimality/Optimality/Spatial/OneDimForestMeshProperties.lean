module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality

/-- Every finite full binary tree has at least one leaf path. -/
theorem OneDimForestMesh.leafPaths_ne_nil (tree : BinaryTree Unit) :
    OneDimForestMesh.cells.leafPaths tree ≠ [] := by
  induction tree with
  | nil => simp [OneDimForestMesh.cells.leafPaths]
  | node _ left right ihLeft ihRight =>
      simp [OneDimForestMesh.cells.leafPaths, ihLeft]

/-- A one-dimensional forest mesh has a nonempty finite physical leaf list. -/
theorem OneDimForestMesh.cells_ne_nil
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : M.cells ≠ [] := by
  let root : Fin rootCount.val := ⟨0, rootCount.property⟩
  have hpaths : OneDimForestMesh.cells.leafPaths (M.refinement root) ≠ [] :=
    OneDimForestMesh.leafPaths_ne_nil _
  obtain ⟨path, paths, hpathsEq⟩ :
      ∃ path paths, OneDimForestMesh.cells.leafPaths (M.refinement root) = path :: paths := by
    cases h : OneDimForestMesh.cells.leafPaths (M.refinement root) with
    | nil => exact False.elim (hpaths h)
    | cons path paths => exact ⟨path, paths, rfl⟩
  apply List.ne_nil_of_mem
  change domain.oneDimForestCell rootCount root path ∈ M.cells
  apply List.mem_flatMap.mpr
  refine ⟨root, by simp, ?_⟩
  apply List.mem_map.mpr
  exact ⟨path, by simp [hpathsEq], rfl⟩

/-- The two physical midpoint children cover their parent interval. -/
theorem SpatialInterval.midpointChild_Icc_union (I : SpatialInterval) :
    Set.Icc (I.midpointChild false).left (I.midpointChild false).right ∪
      Set.Icc (I.midpointChild true).left (I.midpointChild true).right =
        Set.Icc I.left I.right := by
  ext x
  simp only [Set.mem_union, Set.mem_Icc]
  simp [SpatialInterval.midpointChild]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  · intro h
    by_cases hx : x ≤ (I.left + I.right) / 2
    · exact Or.inl ⟨h.1, hx⟩
    · exact Or.inr ⟨by linarith, h.2⟩

/-- The physical leaves of one finite midpoint tree cover its root interval. -/
theorem OneDimForestMesh.leafPaths_cover (tree : BinaryTree Unit)
    (I : SpatialInterval) (x : ℝ) :
    x ∈ Set.Icc I.left I.right ↔
      ∃ path ∈ OneDimForestMesh.cells.leafPaths tree,
        x ∈ Set.Icc (I.dyadicDescendant path).left
          (I.dyadicDescendant path).right := by
  induction tree generalizing I with
  | nil =>
      simp [OneDimForestMesh.cells.leafPaths,
        SpatialInterval.dyadicDescendant]
  | node _ left right ihLeft ihRight =>
      rw [← SpatialInterval.midpointChild_Icc_union I]
      simp only [Set.mem_union]
      rw [ihLeft (I.midpointChild false), ihRight (I.midpointChild true)]
      constructor
      · rintro (⟨path, hpath, hx⟩ | ⟨path, hpath, hx⟩)
        · refine ⟨false :: path, ?_, ?_⟩
          · simp [OneDimForestMesh.cells.leafPaths, hpath]
          · simpa [SpatialInterval.dyadicDescendant] using hx
        · refine ⟨true :: path, ?_, ?_⟩
          · simp [OneDimForestMesh.cells.leafPaths, hpath]
          · simpa [SpatialInterval.dyadicDescendant] using hx
      · rintro ⟨path, hpath, hx⟩
        simp only [OneDimForestMesh.cells.leafPaths,
          List.mem_append, List.mem_map] at hpath
        rcases hpath with ⟨p, hp, hEq⟩ | ⟨p, hp, hEq⟩
        · subst path
          exact Or.inl ⟨p, hp, by simpa [SpatialInterval.dyadicDescendant] using hx⟩
        · subst path
          exact Or.inr ⟨p, hp, by simpa [SpatialInterval.dyadicDescendant] using hx⟩

end SpaceTimeOptimality.Optimality
