module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorCellV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2SharedEdgeInternal

/-!
# An ancestor vertex in a descendant V2 cell is a descendant vertex
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitialV2

/-- A physical vertex of a corrected V2 ancestor that lies in one of its
descendant cells remains an actual vertex of that descendant. -/
theorem ancestor_vertex_in_descendant_cell_is_descendant_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (suffix : List Bool) (x : NVBPlane)
    (hvertex : x ∈ Set.range (a.nodeTriangle node).triangle.points)
    (hcell : x ∈
      (a.nodeTriangle ⟨node.root, node.path ++ suffix⟩).triangle.closedInterior) :
    x ∈ Set.range
      (a.nodeTriangle ⟨node.root, node.path ++ suffix⟩).triangle.points := by
  induction suffix generalizing node with
  | nil => simpa using hvertex
  | cons side rest ih =>
      have hchildCell : x ∈
          (a.nodeTriangle (node.child side)).triangle.closedInterior := by
        apply a.descendant_cell_subset (node.child side) rest
        simpa [PlaneNVBNode.child, List.append_assoc] using hcell
      obtain ⟨i, hi⟩ := hvertex
      have hchildVertex : x ∈
          Set.range (a.nodeTriangle (node.child side)).triangle.points := by
        rw [← hi, a.nodeTriangle_child]
        exact ((a.nodeTriangle node).parent_vertex_mem_selectedChild_iff_vertex_v2
          side i).mp (by simpa [← hi, a.nodeTriangle_child] using hchildCell)
      have hresult := ih (node.child side) hchildVertex
        (by simpa [PlaneNVBNode.child, List.append_assoc] using hcell)
      simpa [PlaneNVBNode.child, List.append_assoc] using hresult

/-- Same-root path prefix formulation of vertex retention. -/
theorem ancestor_vertex_in_cell_of_path_prefix
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (ancestor descendant : PlaneNVBNode r) (x : NVBPlane)
    (hroot : ancestor.root = descendant.root)
    (hprefix : ancestor.path <+: descendant.path)
    (hvertex : x ∈ Set.range (a.nodeTriangle ancestor).triangle.points)
    (hcell : x ∈ (a.nodeTriangle descendant).triangle.closedInterior) :
    x ∈ Set.range (a.nodeTriangle descendant).triangle.points := by
  obtain ⟨suffix, hpath⟩ := hprefix
  have heq : descendant =
      (⟨ancestor.root, ancestor.path ++ suffix⟩ : PlaneNVBNode r) := by
    cases ancestor
    cases descendant
    simp_all
  subst descendant
  exact a.ancestor_vertex_in_descendant_cell_is_descendant_vertex
    ancestor suffix x hvertex hcell

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
