module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeChild
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeLeafNodesAnchor
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildPartition
public import Mathlib.Data.Tree.Basic

/-!
# Closed root-cell coverage for corrected planar V2 forests

Every finite full-binary split tree covers its actual V2 root triangle by its
evaluated leaf triangles. The child partition is generic tagged geometry.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitialV2

private theorem nodeTriangle_child {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (node : PlaneNVBNode r) (side : Bool) :
    a.nodeTriangle (node.child side) =
      (a.nodeTriangle node).selectedChild side := by
  simp [PlaneNVBInitialV2.nodeTriangle, PlaneNVBNode.child,
    TwoDimNVBTriangle.descendant, List.foldl_append]

private theorem node_leafNodes_closed_cells_cover
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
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
        rw [a.nodeTriangle_child node false, a.nodeTriangle_child node true]
        simpa [TwoDimNVBTriangle.selectedChild] using
          (a.nodeTriangle node).closedInterior_eq_children_union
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

/-- The selected V2 leaf closed cells cover exactly their initial root cell. -/
theorem rootSplitTree_closed_cells_cover
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (tree : PlaneNVBRootSplitTree r) :
    (a.val tree.root).triangle.closedInterior =
      ⋃ leaf ∈ tree.leafNodes,
        (a.nodeTriangle leaf).triangle.closedInterior := by
  simpa [PlaneNVBRootSplitTree.leafNodes, PlaneNVBInitialV2.nodeTriangle,
    TwoDimNVBTriangle.descendant] using
    a.node_leafNodes_closed_cells_cover
      (⟨tree.root, []⟩ : PlaneNVBNode r) tree.splits

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
