module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes

/-!
# A missing split history is covered by a current ancestor leaf
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- If a requested history is not an internal node of a finite binary
refinement tree, one of the actual leaves is its ancestor. -/
theorem ancestor_leaf_of_not_internalAt
    {r : ℕ} (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool)
    (hnot : ¬ PlaneNVBTree.isInternalAt tree path) :
    ∃ leaf ∈ node.leafNodes tree,
      leaf.root = node.root ∧ leaf.path <+: node.path ++ path := by
  induction path generalizing node tree with
  | nil =>
      cases tree with
      | nil => exact ⟨node, by simp [leafNodes], rfl, by simp⟩
      | node value left right =>
          cases value
          exact (hnot (by simp [PlaneNVBTree.isInternalAt])).elim
  | cons side rest ih =>
      cases tree with
      | nil =>
          exact ⟨node, by simp [leafNodes], rfl,
            node.path.prefix_append _⟩
      | node value left right =>
          cases value
          cases side
          · have hchild : ¬ PlaneNVBTree.isInternalAt left rest := by
              simpa [PlaneNVBTree.isInternalAt] using hnot
            obtain ⟨leaf, hleaf, hroot, hprefix⟩ :=
              ih (node.child false) left hchild
            refine ⟨leaf, ?_, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inl hleaf
            · simpa [child] using hroot
            · simpa [child, List.append_assoc] using hprefix
          · have hchild : ¬ PlaneNVBTree.isInternalAt right rest := by
              simpa [PlaneNVBTree.isInternalAt] using hnot
            obtain ⟨leaf, hleaf, hroot, hprefix⟩ :=
              ih (node.child true) right hchild
            refine ⟨leaf, ?_, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inr hleaf
            · simpa [child] using hroot
            · simpa [child, List.append_assoc] using hprefix

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
