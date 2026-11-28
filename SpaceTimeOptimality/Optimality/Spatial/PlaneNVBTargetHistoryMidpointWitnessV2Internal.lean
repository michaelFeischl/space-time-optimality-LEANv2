module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexPersistenceV2Internal

/-!
# A target history has a current ancestor or exposes its split midpoint
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- Every leaf of a subtree retains the subtree's root index. -/
theorem leaf_root_eq
    {r : ℕ} (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (leaf : PlaneNVBNode r) (hleaf : leaf ∈ node.leafNodes tree) :
    leaf.root = node.root := by
  induction tree generalizing node with
  | nil =>
      simp [leafNodes] at hleaf
      subst leaf
      rfl
  | node value left right ihLeft ihRight =>
      cases value
      simp only [leafNodes, List.mem_append] at hleaf
      rcases hleaf with hl | hr
      · simpa [child] using ihLeft (node.child false) hl
      · simpa [child] using ihRight (node.child true) hr

/-- Along a requested history, either a current leaf is an ancestor of
that history, or the requested node was split and its refinement midpoint
survives as a vertex of an actual current leaf. -/
theorem ancestor_or_midpoint_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool) :
    (∃ leaf ∈ node.leafNodes tree,
        leaf.root = node.root ∧
          leaf.path <+: node.path ++ path) ∨
      (∃ leaf ∈ node.leafNodes tree,
        (a.nodeTriangle ⟨node.root, node.path ++ path⟩).edgeMidpoint ∈
          Set.range (a.nodeTriangle leaf).triangle.points) := by
  induction path generalizing node tree with
  | nil =>
      cases tree with
      | nil =>
          left
          exact ⟨node, by simp [leafNodes], rfl, by simp⟩
      | node value left right =>
          cases value
          right
          have hmid :
              (a.nodeTriangle node).edgeMidpoint ∈
                Set.range (a.nodeTriangle (node.child false)).triangle.points := by
            rw [a.nodeTriangle_child]
            exact ⟨1, by simp [TwoDimNVBTriangle.selectedChild]⟩
          obtain ⟨leaf, hleaf, hvertex⟩ :=
            vertex_persists_to_leaf a (node.child false) left hmid
          refine ⟨leaf, ?_, ?_⟩
          · simp only [leafNodes, List.mem_append]
            exact Or.inl hleaf
          · simpa using hvertex
  | cons side rest ih =>
      cases tree with
      | nil =>
          left
          exact ⟨node, by simp [leafNodes], rfl,
            node.path.prefix_append _⟩
      | node value left right =>
          cases value
          cases side
          · rcases ih (node.child false) left with hancestor | hmidpoint
            · left
              obtain ⟨leaf, hleaf, hroot, hpath⟩ := hancestor
              refine ⟨leaf, ?_, ?_, ?_⟩
              · simp only [leafNodes, List.mem_append]
                exact Or.inl hleaf
              · simpa [child] using hroot
              · simpa [child, List.append_assoc] using hpath
            · right
              obtain ⟨leaf, hleaf, hvertex⟩ := hmidpoint
              refine ⟨leaf, ?_, ?_⟩
              · simp only [leafNodes, List.mem_append]
                exact Or.inl hleaf
              · simpa [child, List.append_assoc] using hvertex
          · rcases ih (node.child true) right with hancestor | hmidpoint
            · left
              obtain ⟨leaf, hleaf, hroot, hpath⟩ := hancestor
              refine ⟨leaf, ?_, ?_, ?_⟩
              · simp only [leafNodes, List.mem_append]
                exact Or.inr hleaf
              · simpa [child] using hroot
              · simpa [child, List.append_assoc] using hpath
            · right
              obtain ⟨leaf, hleaf, hvertex⟩ := hmidpoint
              refine ⟨leaf, ?_, ?_⟩
              · simp only [leafNodes, List.mem_append]
                exact Or.inr hleaf
              · simpa [child, List.append_assoc] using hvertex

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
