module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinement
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells

public section

namespace SpaceTimeOptimality.Optimality

/-- Every fine leaf path extends a leaf path of the coarse midpoint tree. -/
theorem OneDimTreeRefines.fine_leaf_extends_coarse_leaf
    {coarse fine : BinaryTree Unit}
    (h : OneDimTreeRefines coarse fine) (q : List Bool)
    (hq : q ∈ OneDimForestMesh.cells.leafPaths fine) :
    ∃ p ∈ OneDimForestMesh.cells.leafPaths coarse,
      ∃ suffix : List Bool, q = p ++ suffix := by
  induction h generalizing q with
  | leaf fine =>
      exact ⟨[], by simp [OneDimForestMesh.cells.leafPaths], q, by simp⟩
  | node hleft hright ihLeft ihRight =>
      simp only [OneDimForestMesh.cells.leafPaths,
        List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · obtain ⟨p, hp, suffix, heq⟩ := ihLeft q' hq'
        refine ⟨false :: p, ?_, suffix, ?_⟩
        · simp [OneDimForestMesh.cells.leafPaths, hp]
        · simp [heq]
      · obtain ⟨p, hp, suffix, heq⟩ := ihRight q' hq'
        refine ⟨true :: p, ?_, suffix, ?_⟩
        · simp [OneDimForestMesh.cells.leafPaths, hp]
        · simp [heq]

/-- Leaf-path extension characterizes recursive midpoint tree refinement. -/
theorem OneDimTreeRefines.of_fine_leaf_extends_coarse_leaf
    (coarse fine : BinaryTree Unit)
    (h : ∀ q ∈ OneDimForestMesh.cells.leafPaths fine,
      ∃ p ∈ OneDimForestMesh.cells.leafPaths coarse,
        ∃ suffix : List Bool, q = p ++ suffix) :
    OneDimTreeRefines coarse fine := by
  induction coarse generalizing fine with
  | nil => exact .leaf _
  | node value left right ihLeft ihRight =>
      cases value
      cases fine with
      | nil =>
          obtain ⟨p, hp, suffix, heq⟩ :=
            h [] (by simp [OneDimForestMesh.cells.leafPaths])
          simp only [OneDimForestMesh.cells.leafPaths,
            List.mem_append, List.mem_map] at hp
          rcases hp with ⟨p', _, rfl⟩ | ⟨p', _, rfl⟩
          · simp at heq
          · simp at heq
      | node value' fineLeft fineRight =>
          cases value'
          apply OneDimTreeRefines.node
          · apply ihLeft fineLeft
            intro q hq
            obtain ⟨p, hp, suffix, heq⟩ := h (false :: q)
              (by simp [OneDimForestMesh.cells.leafPaths, hq])
            simp only [OneDimForestMesh.cells.leafPaths,
              List.mem_append, List.mem_map] at hp
            rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
            · refine ⟨p', hp', suffix, ?_⟩
              simpa using congrArg List.tail heq
            · simp at heq
          · apply ihRight fineRight
            intro q hq
            obtain ⟨p, hp, suffix, heq⟩ := h (true :: q)
              (by simp [OneDimForestMesh.cells.leafPaths, hq])
            simp only [OneDimForestMesh.cells.leafPaths,
              List.mem_append, List.mem_map] at hp
            rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
            · simp at heq
            · refine ⟨p', hp', suffix, ?_⟩
              simpa using congrArg List.tail heq

theorem OneDimTreeRefines.iff_fine_leaf_extends_coarse_leaf
    (coarse fine : BinaryTree Unit) :
    OneDimTreeRefines coarse fine ↔
      ∀ q ∈ OneDimForestMesh.cells.leafPaths fine,
        ∃ p ∈ OneDimForestMesh.cells.leafPaths coarse,
          ∃ suffix : List Bool, q = p ++ suffix := by
  constructor
  · intro h q hq
    exact h.fine_leaf_extends_coarse_leaf q hq
  · exact of_fine_leaf_extends_coarse_leaf coarse fine

end SpaceTimeOptimality.Optimality
