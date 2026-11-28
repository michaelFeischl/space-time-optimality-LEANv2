module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2Internal

/-!
# The finite current physical edge-star patch as a simultaneous raw split

Conformity of the result needs the separate pairwise boundary proof.
-/

@[expose] public section

open Set
open scoped Classical

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

theorem mem_refinementEdgeStar_iff
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node other : PlaneNVBNode r) :
    other ∈ M.refinementEdgeStar node ↔
      other ∈ M.leafNodes ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior := by
  simp [refinementEdgeStar]

/-- Exact leaf-list semantics: bisect precisely current leaves incident to
the whole marked edge, and retain all others. -/
theorem splitRefinementEdgeStar_leafNodes
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    (M.splitRefinementEdgeStar node).leafNodes =
      M.leafNodes.flatMap fun leaf =>
        if segment ℝ ((a.nodeTriangle node).triangle.points 0)
              ((a.nodeTriangle node).triangle.points 2) ⊆
            (a.nodeTriangle leaf).triangle.closedInterior
        then [leaf.child false, leaf.child true] else [leaf] := by
  classical
  rw [splitRefinementEdgeStar, splitSelected_leafNodes]
  apply List.flatMap_congr
  intro leaf hleaf
  simp [mem_refinementEdgeStar_iff, hleaf]

/-- The marked current leaf is actually bisected by the edge-star raw
operation: both of its children occur in the output leaf list. -/
theorem splitRefinementEdgeStar_marked_children_mem
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) :
    node.child false ∈ (M.splitRefinementEdgeStar node).leafNodes ∧
      node.child true ∈ (M.splitRefinementEdgeStar node).leafNodes := by
  classical
  rw [splitRefinementEdgeStar_leafNodes]
  have hinc := refinementEdge_subset_nodeCell a node
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨node, hnode, ?_⟩
    simp [hinc]
  · apply List.mem_flatMap.mpr
    refine ⟨node, hnode, ?_⟩
    simp [hinc]

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
