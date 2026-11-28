module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorCellV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangle

/-!
# A physical vertex survives to a leaf of any finite corrected V2 subtree
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- Every parent vertex occurs as an actual vertex of at least one selected
NVB child. -/
theorem vertex_mem_some_selectedChild (t : TwoDimNVBTriangle)
    {x : NVBPlane} (hx : x ∈ Set.range t.triangle.points) :
    ∃ side : Bool,
      x ∈ Set.range (t.selectedChild side).triangle.points := by
  obtain ⟨i, rfl⟩ := hx
  fin_cases i
  · refine ⟨false, 0, ?_⟩
    simp [selectedChild]
  · refine ⟨false, 2, ?_⟩
    simp [selectedChild]
  · refine ⟨true, 0, ?_⟩
    simp [selectedChild]

end TwoDimNVBTriangle

namespace PlaneNVBNode

/-- A geometric vertex of a tagged node remains a vertex of at least one
eventual leaf in every finite subtree rooted at that node. -/
theorem vertex_persists_to_leaf
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (tree : BinaryTree Unit) {x : NVBPlane}
    (hx : x ∈ Set.range (a.nodeTriangle node).triangle.points) :
    ∃ leaf ∈ node.leafNodes tree,
      x ∈ Set.range (a.nodeTriangle leaf).triangle.points := by
  induction tree generalizing node with
  | nil =>
      exact ⟨node, by simp [leafNodes], hx⟩
  | node value left right ihLeft ihRight =>
      cases value
      obtain ⟨side, hchild⟩ :=
        (a.nodeTriangle node).vertex_mem_some_selectedChild hx
      have hchild' :
          x ∈ Set.range (a.nodeTriangle (node.child side)).triangle.points := by
        rw [a.nodeTriangle_child]
        exact hchild
      cases side
      · obtain ⟨leaf, hleaf, hvertex⟩ :=
          ihLeft (node.child false) hchild'
        refine ⟨leaf, ?_, hvertex⟩
        simp only [leafNodes, List.mem_append]
        exact Or.inl hleaf
      · obtain ⟨leaf, hleaf, hvertex⟩ :=
          ihRight (node.child true) hchild'
        refine ⟨leaf, ?_, hvertex⟩
        simp only [leafNodes, List.mem_append]
        exact Or.inr hleaf

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
