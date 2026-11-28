module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestNode
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeLeafNodesAnchor
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildPartition
public import Mathlib.Data.Tree.Basic

/-!
# Finite planar NVB split trees

Every `BinaryTree Unit` is a finite full binary split history. Its leaves carry
the actual root-and-path identities of evaluated planar NVB forest nodes.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBInitial

private theorem node_leafNodes_closed_cells_cover
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
    (node : PlaneNVBNode r) (splits : BinaryTree Unit) :
    (a.nodeTriangle node).triangle.closedInterior =
      ⋃ leaf ∈ node.leafNodes splits,
        (a.nodeTriangle leaf).triangle.closedInterior := by
  induction splits generalizing node with
  | nil => simp [PlaneNVBNode.leafNodes]
  | node value left right ihLeft ihRight =>
      cases value
      have hsplit : (a.nodeTriangle node).triangle.closedInterior =
          (a.nodeTriangle (node.child false)).triangle.closedInterior ∪
            (a.nodeTriangle (node.child true)).triangle.closedInterior := by
        rw [a.nodeTriangle_leftChild, a.nodeTriangle_rightChild]
        exact (a.nodeTriangle node).closedInterior_eq_children_union
      rw [hsplit, ihLeft (node.child false), ihRight (node.child true)]
      ext x
      simp only [PlaneNVBNode.leafNodes, List.mem_append,
        Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨leaf, hleft, hx⟩ | ⟨leaf, hright, hx⟩)
        · exact ⟨leaf, Or.inl hleft, hx⟩
        · exact ⟨leaf, Or.inr hright, hx⟩
      · rintro ⟨leaf, (hleft | hright), hx⟩
        · exact Or.inl ⟨leaf, hleft, hx⟩
        · exact Or.inr ⟨leaf, hright, hx⟩

/-- The selected leaf closed cells cover exactly one initial root closed cell. -/
theorem rootSplitTree_closed_cells_cover
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
    (tree : PlaneNVBRootSplitTree r) :
    (a.val tree.root).triangle.closedInterior =
      ⋃ leaf ∈ tree.leafNodes,
        (a.nodeTriangle leaf).triangle.closedInterior := by
  simpa [PlaneNVBRootSplitTree.leafNodes] using
    a.node_leafNodes_closed_cells_cover
      (⟨tree.root, []⟩ : PlaneNVBNode r) tree.splits

end PlaneNVBInitial
end SpaceTimeOptimality.Optimality
