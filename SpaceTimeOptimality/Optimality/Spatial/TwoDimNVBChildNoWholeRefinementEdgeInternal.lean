module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2SharedEdgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildEdgeTracesInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildSupport

/-!
# One bisection removes the whole parent refinement edge from each child
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- Neither first child contains the entire parent physical refinement
edge. Each child omits one endpoint of that edge. -/
theorem parent_refinement_edge_not_subset_selectedChild
    (t : TwoDimNVBTriangle) (side : Bool) :
    ¬ segment ℝ (t.triangle.points 0) (t.triangle.points 2) ⊆
      (t.selectedChild side).triangle.closedInterior := by
  intro hsubset
  cases side
  · have hvertex := (t.parent_vertex_mem_selectedChild_iff_vertex_v2 false 2).mp
      (hsubset (right_mem_segment ℝ _ _))
    simp only [selectedChild, Bool.false_eq_true, ite_false,
      t.leftChild_vertex_range] at hvertex
    have hne20 : t.triangle.points 2 ≠ t.triangle.points 0 := by
      intro h
      exact (show (2 : Fin 3) ≠ 0 by decide)
        (t.triangle.independent.injective h)
    have hne21 : t.triangle.points 2 ≠ t.triangle.points 1 := by
      intro h
      exact (show (2 : Fin 3) ≠ 1 by decide)
        (t.triangle.independent.injective h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvertex
    rcases hvertex with h20 | h2mid | h21
    · exact hne20 h20
    · exact t.midpoint_ne_right h2mid
    · exact hne21 h21
  · have hvertex := (t.parent_vertex_mem_selectedChild_iff_vertex_v2 true 0).mp
      (hsubset (left_mem_segment ℝ _ _))
    simp only [selectedChild, ite_true, t.rightChild_vertex_range] at hvertex
    have hne02 : t.triangle.points 0 ≠ t.triangle.points 2 := by
      intro h
      exact (show (0 : Fin 3) ≠ 2 by decide)
        (t.triangle.independent.injective h)
    have hne01 : t.triangle.points 0 ≠ t.triangle.points 1 := by
      intro h
      exact (show (0 : Fin 3) ≠ 1 by decide)
        (t.triangle.independent.injective h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvertex
    rcases hvertex with h02 | h0mid | h01
    · exact hne02 h02
    · exact t.midpoint_ne_left h0mid
    · exact hne01 h01

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
