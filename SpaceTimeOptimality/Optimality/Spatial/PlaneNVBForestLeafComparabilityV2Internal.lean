module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes
public import Mathlib.Data.List.Infix

/-!
# Path comparability with a current binary-forest leaf

This is a structural prerequisite for comparing a uniform-generation node
with an arbitrary current adaptive leaf in the corrected V2 forest.
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- Every finite binary refinement subtree has a leaf descending from its
root history. -/
theorem exists_descendant_leaf {r : ℕ} (node : PlaneNVBNode r)
    (tree : BinaryTree Unit) :
    ∃ leaf ∈ node.leafNodes tree,
      leaf.root = node.root ∧ node.path <+: leaf.path := by
  induction tree generalizing node with
  | nil =>
      exact ⟨node, by simp [leafNodes], rfl, List.prefix_refl _⟩
  | node value left right ihLeft ihRight =>
      cases value
      obtain ⟨leaf, hleaf, hroot, hprefix⟩ := ihLeft (node.child false)
      refine ⟨leaf, ?_, ?_, ?_⟩
      · simp only [leafNodes, List.mem_append]
        exact Or.inl hleaf
      · simpa [child] using hroot
      · exact (by simp [child, List.prefix_append] :
          node.path <+: (node.child false).path).trans hprefix

/-- Given any requested path below a root, some actual leaf of the finite
tree is comparable to that path by ancestry in the same root. The lemma does
not assert which side of the comparison holds. -/
theorem exists_comparable_leaf {r : ℕ} (node : PlaneNVBNode r)
    (tree : BinaryTree Unit) (path : List Bool) :
    ∃ leaf ∈ node.leafNodes tree,
      leaf.root = node.root ∧
        (leaf.path <+: node.path ++ path ∨
          node.path ++ path <+: leaf.path) := by
  induction path generalizing node tree with
  | nil =>
      obtain ⟨leaf, hleaf, hroot, hprefix⟩ :=
        exists_descendant_leaf node tree
      exact ⟨leaf, hleaf, hroot, Or.inr (by simpa using hprefix)⟩
  | cons side rest ih =>
      cases tree with
      | nil =>
          refine ⟨node, by simp [leafNodes], rfl, Or.inl ?_⟩
          exact node.path.prefix_append _
      | node value left right =>
          cases value
          cases side
          · obtain ⟨leaf, hleaf, hroot, hcomparable⟩ :=
              ih (node.child false) left
            refine ⟨leaf, ?_, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inl hleaf
            · simpa [child] using hroot
            · simpa [child, List.append_assoc] using hcomparable
          · obtain ⟨leaf, hleaf, hroot, hcomparable⟩ :=
              ih (node.child true) right
            refine ⟨leaf, ?_, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inr hleaf
            · simpa [child] using hroot
            · simpa [child, List.append_assoc] using hcomparable

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
