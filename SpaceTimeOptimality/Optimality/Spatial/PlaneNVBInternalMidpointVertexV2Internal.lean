module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexPersistenceV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-!
# An internal corrected V2 forest history inserts its edge midpoint
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- If a history is internal in a finite subtree, its physical NVB midpoint
survives as a vertex of an actual leaf of that subtree. -/
theorem midpoint_vertex_of_internalAt
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool)
    (hinternal : PlaneNVBTree.isInternalAt tree path) :
    ∃ leaf ∈ node.leafNodes tree,
      (a.nodeTriangle ⟨node.root, node.path ++ path⟩).edgeMidpoint ∈
        Set.range (a.nodeTriangle leaf).triangle.points := by
  induction path generalizing node tree with
  | nil =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt] at hinternal
      | node value left right =>
          cases value
          have hmid : (a.nodeTriangle node).edgeMidpoint ∈
              Set.range (a.nodeTriangle (node.child false)).triangle.points := by
            rw [a.nodeTriangle_child]
            exact ⟨1, by simp [TwoDimNVBTriangle.selectedChild]⟩
          obtain ⟨leaf, hleaf, hvertex⟩ :=
            vertex_persists_to_leaf a (node.child false) left hmid
          refine ⟨leaf, ?_, by simpa using hvertex⟩
          simp only [leafNodes, List.mem_append]
          exact Or.inl hleaf
  | cons side rest ih =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt] at hinternal
      | node value left right =>
          cases value
          cases side
          · have hchild : PlaneNVBTree.isInternalAt left rest := by
              simpa [PlaneNVBTree.isInternalAt] using hinternal
            obtain ⟨leaf, hleaf, hvertex⟩ :=
              ih (node.child false) left hchild
            refine ⟨leaf, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inl hleaf
            · simpa [child, List.append_assoc] using hvertex
          · have hchild : PlaneNVBTree.isInternalAt right rest := by
              simpa [PlaneNVBTree.isInternalAt] using hinternal
            obtain ⟨leaf, hleaf, hvertex⟩ :=
              ih (node.child true) right hchild
            refine ⟨leaf, ?_, ?_⟩
            · simp only [leafNodes, List.mem_append]
              exact Or.inr hleaf
            · simpa [child, List.append_assoc] using hvertex

end PlaneNVBNode

namespace PlaneNVBRawForestMeshV2

/-- A split history in a corrected V2 raw forest has a physical midpoint
that is an actual vertex of one of its output leaves. -/
theorem internalAt_midpoint_vertex_of_leaf
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hinternal : PlaneNVBTree.isInternalAt
      (M.refinement node.root) node.path) :
    ∃ leaf ∈ M.leafNodes,
      (a.nodeTriangle node).edgeMidpoint ∈
        Set.range (a.nodeTriangle leaf).triangle.points := by
  obtain ⟨leaf, hleaf, hvertex⟩ :=
    PlaneNVBNode.midpoint_vertex_of_internalAt a
      (⟨node.root, []⟩ : PlaneNVBNode r)
      (M.refinement node.root) node.path hinternal
  refine ⟨leaf, ?_, by simpa using hvertex⟩
  apply List.mem_flatMap.mpr
  refine ⟨node.root, by simp, ?_⟩
  simpa [leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes] using hleaf

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
