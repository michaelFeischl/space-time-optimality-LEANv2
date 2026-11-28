module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestCurrentLeafComparabilityV2Internal

/-!
# Closed-cell containment along corrected V2 forest histories
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitialV2

/-- The closed physical cell of a selected child lies in its parent's cell. -/
theorem nodeTriangle_child_cell_subset
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (side : Bool) :
    (a.nodeTriangle (node.child side)).triangle.closedInterior ⊆
      (a.nodeTriangle node).triangle.closedInterior := by
  rw [a.nodeTriangle_child]
  cases side
  · simpa [TwoDimNVBTriangle.selectedChild] using
      (a.nodeTriangle node).leftChild_cell_subset
  · simpa [TwoDimNVBTriangle.selectedChild] using
      (a.nodeTriangle node).rightChild_cell_subset

/-- Any finite continuation of a corrected V2 node history has a closed
physical cell contained in that node's cell. -/
theorem descendant_cell_subset
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (suffix : List Bool) :
    (a.nodeTriangle ⟨node.root, node.path ++ suffix⟩).triangle.closedInterior ⊆
      (a.nodeTriangle node).triangle.closedInterior := by
  induction suffix generalizing node with
  | nil => simp
  | cons side rest ih =>
      have hrec := ih (node.child side)
      have hchild := nodeTriangle_child_cell_subset a node side
      simpa [PlaneNVBNode.child, List.append_assoc] using hrec.trans hchild

/-- A same-root history prefix gives physical closed-cell containment. -/
theorem cell_subset_of_path_prefix
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (ancestor descendant : PlaneNVBNode r)
    (hroot : ancestor.root = descendant.root)
    (hpath : ancestor.path <+: descendant.path) :
    (a.nodeTriangle descendant).triangle.closedInterior ⊆
      (a.nodeTriangle ancestor).triangle.closedInterior := by
  obtain ⟨suffix, hsuffix⟩ := hpath
  have hnode : descendant =
      (⟨ancestor.root, ancestor.path ++ suffix⟩ : PlaneNVBNode r) := by
    cases ancestor
    cases descendant
    simp_all
  subst descendant
  exact descendant_cell_subset a ancestor suffix

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
