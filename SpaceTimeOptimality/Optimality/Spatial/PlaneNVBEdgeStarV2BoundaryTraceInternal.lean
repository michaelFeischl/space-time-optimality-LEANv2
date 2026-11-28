module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildEdgeTracesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2FaceStepInternal

/-!
# Child versus unchanged-neighbor physical traces off the split edge
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset_parent_boundary
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

/-- When two conforming parent triangles share the first nonrefinement
edge of `t`, splitting `t` leaves that edge whole on the left and only its
opposite endpoint on the right. These are actual physical intersections
with the unchanged neighbor `u`. -/
theorem selectedChild_inter_unsplit_first_nonrefinement_edge
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hE : Set.range t.triangle.points ∩ Set.range u.triangle.points =
      {t.triangle.points 0, t.triangle.points 1})
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        u.triangle.closedInterior =
      if side then ({t.triangle.points 1} : Set NVBPlane)
      else segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
  have hinter :
      (t.selectedChild side).triangle.closedInterior ∩ u.triangle.closedInterior =
        (t.selectedChild side).triangle.closedInterior ∩
          (t.triangle.closedInterior ∩ u.triangle.closedInterior) := by
    ext x
    constructor
    · rintro ⟨hx, hu⟩
      exact ⟨hx, t.selectedChild_cell_subset_parent_boundary side hx, hu⟩
    · rintro ⟨hx, _, hu⟩
      exact ⟨hx, hu⟩
  rw [hinter, hface, hE, convexHull_pair]
  cases side
  · simpa [selectedChild] using t.leftChild_inter_first_parent_side
  · simpa [selectedChild] using t.rightChild_inter_first_parent_side

/-- On the second nonrefinement parent edge, the right child keeps the
whole edge and the left child meets it only at the opposite endpoint. -/
theorem selectedChild_inter_unsplit_second_nonrefinement_edge
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hE : Set.range t.triangle.points ∩ Set.range u.triangle.points =
      {t.triangle.points 1, t.triangle.points 2})
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        u.triangle.closedInterior =
      if side then segment ℝ (t.triangle.points 1) (t.triangle.points 2)
      else ({t.triangle.points 1} : Set NVBPlane) := by
  have hinter :
      (t.selectedChild side).triangle.closedInterior ∩ u.triangle.closedInterior =
        (t.selectedChild side).triangle.closedInterior ∩
          (t.triangle.closedInterior ∩ u.triangle.closedInterior) := by
    ext x
    constructor
    · rintro ⟨hx, hu⟩
      exact ⟨hx, t.selectedChild_cell_subset_parent_boundary side hx, hu⟩
    · rintro ⟨hx, _, hu⟩
      exact ⟨hx, hu⟩
  rw [hinter, hface, hE, convexHull_pair]
  cases side
  · simpa [selectedChild] using t.leftChild_inter_second_parent_side
  · simpa [selectedChild] using t.rightChild_inter_second_parent_side

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
