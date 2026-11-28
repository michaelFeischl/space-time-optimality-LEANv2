module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTreeMeetAnchor

/-! One-dimensional conforming FE membership under the actual tree meet. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem leafPaths_meet_mem_left_or_right
    (t u : BinaryTree Unit) (path : List Bool)
    (hpath : path ∈ OneDimForestMesh.cells.leafPaths
      (OneDimTreeRefines.meet t u)) :
    path ∈ OneDimForestMesh.cells.leafPaths t ∨
      path ∈ OneDimForestMesh.cells.leafPaths u := by
  induction t generalizing u path with
  | nil =>
      left
      simpa [OneDimTreeRefines.meet, OneDimForestMesh.cells.leafPaths] using hpath
  | node _ left right ihLeft ihRight =>
      cases u with
      | nil =>
          right
          simpa [OneDimTreeRefines.meet, OneDimForestMesh.cells.leafPaths] using hpath
      | node _ left' right' =>
          simp only [OneDimTreeRefines.meet, OneDimForestMesh.cells.leafPaths,
            List.mem_append, List.mem_map] at hpath ⊢
          rcases hpath with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · rcases ihLeft left' q hq with hqLeft | hqRight
            · left
              left
              exact ⟨q, hqLeft, rfl⟩
            · right
              left
              exact ⟨q, hqRight, rfl⟩
          · rcases ihRight right' q hq with hqLeft | hqRight
            · left
              right
              exact ⟨q, hqLeft, rfl⟩
            · right
              right
              exact ⟨q, hqRight, rfl⟩

/-- A leaf of the common coarsening is a physical leaf of at least one operand. -/
theorem OneDimForestMesh.treeMeet_cells_mem_left_or_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) (T : SpatialInterval)
    (hT : T ∈ (M.treeMeet N).cells) :
    T ∈ M.cells ∨ T ∈ N.cells := by
  obtain ⟨root, hroot, hcell⟩ := List.mem_flatMap.mp hT
  obtain ⟨path, hpath, rfl⟩ := List.mem_map.mp hcell
  have hpath' := leafPaths_meet_mem_left_or_right
    (M.refinement root) (N.refinement root) path hpath
  rcases hpath' with hM | hN
  · left
    apply List.mem_flatMap.mpr
    exact ⟨root, hroot, List.mem_map.mpr ⟨path, hM, rfl⟩⟩
  · right
    apply List.mem_flatMap.mpr
    exact ⟨root, hroot, List.mem_map.mpr ⟨path, hN, rfl⟩⟩

/-- Membership in both actual one-dimensional conforming FE spaces implies
membership in the exact largest common coarsening's FE space. -/
theorem oneDimConformingFESpace_mem_treeMeet_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M N : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hM : u ∈ oneDimConformingFESpace domain rootCount p M)
    (hN : u ∈ oneDimConformingFESpace domain rootCount p N) :
    u ∈ oneDimConformingFESpace domain rootCount p (M.treeMeet N) := by
  intro T hT
  rcases M.treeMeet_cells_mem_left_or_right N T hT with hT_M | hT_N
  · exact hM T hT_M
  · exact hN T hT_N

end SpaceTimeOptimality.Optimality
