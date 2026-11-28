module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2TaggedMatchingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2NonrefinementEdgeInternal

/-!
# Untagged-edge matching after one simultaneous planar NVB generation
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset_parent
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

/-- If a selected child contains both vertices of an untagged parent edge,
that old edge is exactly the child's refinement edge. -/
theorem selectedChild_refinement_edge_eq_full_nonrefinement_edge
    (t : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hE : E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 1, t.triangle.points 2})
    (side : Bool)
    (hsub : E ⊆ Set.range (t.selectedChild side).triangle.points) :
    ({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) = E := by
  rcases hE with hfirst | hsecond
  · cases side
    · simp [selectedChild, hfirst]
    · have h0 : t.triangle.points 0 ∈
          Set.range t.rightChild.triangle.points ∩
            segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
        constructor
        · exact hsub (by rw [hfirst]; simp)
        · exact left_mem_segment _ _ _
      rw [t.rightChild_vertices_on_first_side] at h0
      have h01 : t.triangle.points 0 = t.triangle.points 1 :=
        Set.mem_singleton_iff.mp h0
      exact (show (0 : Fin 3) ≠ 1 by decide)
        ((t.triangle.independent.injective h01)) |>.elim
  · cases side
    · have h2 : t.triangle.points 2 ∈
          Set.range t.leftChild.triangle.points ∩
            segment ℝ (t.triangle.points 1) (t.triangle.points 2) := by
        constructor
        · exact hsub (by rw [hsecond]; simp)
        · exact right_mem_segment _ _ _
      rw [t.leftChild_vertices_on_second_side] at h2
      have h21 : t.triangle.points 2 = t.triangle.points 1 :=
        Set.mem_singleton_iff.mp h2
      exact (show (2 : Fin 3) ≠ 1 by decide)
        ((t.triangle.independent.injective h21)) |>.elim
    · simpa [selectedChild, hsecond] using t.rightChild_refinement_edge_eq_second_parent_side

/-- Over a shared untagged full parent edge, any child pair sharing a full
edge has exactly the old edge as its common child vertices; it is the
refinement edge of both children. -/
theorem selectedChildren_matching_of_shared_untagged_parent_edge
    (t u : TwoDimNVBTriangle)
    (E : Set NVBPlane)
    (hE : E = Set.range t.triangle.points ∩ Set.range u.triangle.points)
    (hcard : E.ncard = 2)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ E)
    (ht : E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 1, t.triangle.points 2})
    (hu : E = {u.triangle.points 0, u.triangle.points 1} ∨
      E = {u.triangle.points 1, u.triangle.points 2})
    (side otherSide : Bool)
    (hchildcard : (Set.range (t.selectedChild side).triangle.points ∩
      Set.range (u.selectedChild otherSide).triangle.points).ncard = 2) :
    (({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) =
      (Set.range (t.selectedChild side).triangle.points ∩
        Set.range (u.selectedChild otherSide).triangle.points) ↔
     ({(u.selectedChild otherSide).triangle.points 0,
        (u.selectedChild otherSide).triangle.points 2} : Set NVBPlane) =
      (Set.range (t.selectedChild side).triangle.points ∩
        Set.range (u.selectedChild otherSide).triangle.points)) := by
  let C : Set NVBPlane := Set.range (t.selectedChild side).triangle.points ∩
    Set.range (u.selectedChild otherSide).triangle.points
  have htraceT := t.selectedChild_nonrefinement_edge_trace_and_vertices E ht side
  have hCF : C ⊆ convexHull ℝ E := by
    intro x hx
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hx
    have hpCell : x ∈ (t.selectedChild side).triangle.closedInterior := by
      rw [← hp]
      exact (t.selectedChild side).triangle.point_mem_closedInterior p
    have hqCell : x ∈ (u.selectedChild otherSide).triangle.closedInterior := by
      rw [← hq]
      exact (u.selectedChild otherSide).triangle.point_mem_closedInterior q
    rw [← hface]
    exact ⟨t.selectedChild_cell_subset_parent side hpCell,
      u.selectedChild_cell_subset_parent otherSide hqCell⟩
  have hCE : C ⊆ E := by
    intro x hx
    exact htraceT.2 ⟨hx.1, hCF hx⟩
  have hfin : E.Finite := by
    rw [hE]
    exact (Set.finite_range _).inter_of_left _
  have hCeqE : C = E :=
    Set.eq_of_subset_of_ncard_le hCE (by rw [hcard, hchildcard]) hfin
  have hTsub : E ⊆ Set.range (t.selectedChild side).triangle.points := by
    rw [← hCeqE]
    exact Set.inter_subset_left
  have hUsub : E ⊆ Set.range (u.selectedChild otherSide).triangle.points := by
    rw [← hCeqE]
    exact Set.inter_subset_right
  have htedge := t.selectedChild_refinement_edge_eq_full_nonrefinement_edge
    E ht side hTsub
  have huedge := u.selectedChild_refinement_edge_eq_full_nonrefinement_edge
    E hu otherSide hUsub
  change ({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) = C ↔
      ({(u.selectedChild otherSide).triangle.points 0,
        (u.selectedChild otherSide).triangle.points 2} : Set NVBPlane) = C
  rw [hCeqE, htedge, huedge]

end TwoDimNVBTriangle

end SpaceTimeOptimality.Optimality
