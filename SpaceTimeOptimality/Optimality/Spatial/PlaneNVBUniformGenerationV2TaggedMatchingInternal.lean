module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildEdgeTracesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2ConformityInternal

/-!
# Tagged-edge matching after one simultaneous planar NVB generation

This is the tagged-parent-edge branch of the matching-label induction.
It does not yet establish all-uniform-generation conformity.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The parent refinement midpoint is the selected child's actual vertex 1. -/
theorem selectedChild_points_one_eq_edgeMidpoint
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.points 1 = t.edgeMidpoint := by
  cases side <;> simp [selectedChild]

/-- A selected child's refinement-edge endpoint pair excludes the parent's
refinement midpoint, which is the child's vertex 1. -/
theorem edgeMidpoint_not_mem_selectedChild_refinement_edge
    (t : TwoDimNVBTriangle) (side : Bool) :
    t.edgeMidpoint ∉
      ({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) := by
  rw [← t.selectedChild_points_one_eq_edgeMidpoint side]
  intro h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h
  · exact (show (1 : Fin 3) ≠ 0 by decide)
      ((t.selectedChild side).triangle.independent.injective h)
  · exact (show (1 : Fin 3) ≠ 2 by decide)
      ((t.selectedChild side).triangle.independent.injective h)

/-- The first nonrefinement parent side becomes the left child's actual
refinement edge after one simultaneous generation. -/
theorem leftChild_refinement_edge_eq_first_parent_side
    (t : TwoDimNVBTriangle) :
    ({t.leftChild.triangle.points 0,
        t.leftChild.triangle.points 2} : Set NVBPlane) =
      {t.triangle.points 0, t.triangle.points 1} := by
  simp [leftChild_points_zero, leftChild_points_two]

/-- The second nonrefinement parent side becomes the right child's actual
refinement edge after one simultaneous generation. -/
theorem rightChild_refinement_edge_eq_second_parent_side
    (t : TwoDimNVBTriangle) :
    ({t.rightChild.triangle.points 0,
        t.rightChild.triangle.points 2} : Set NVBPlane) =
      {t.triangle.points 1, t.triangle.points 2} := by
  simp [rightChild_points_zero, rightChild_points_two, Set.pair_comm]

/-- If two parent refinement midpoints agree, every pair of selected
children shares that midpoint as an actual vertex, so neither child's
refinement edge can be their entire common child-vertex set. -/
theorem selectedChildren_matching_of_shared_parent_midpoint
    (t u : TwoDimNVBTriangle) (hmid : t.edgeMidpoint = u.edgeMidpoint)
    (side otherSide : Bool) :
    ({(t.selectedChild side).triangle.points 0,
        (t.selectedChild side).triangle.points 2} : Set NVBPlane) ≠
        (Set.range (t.selectedChild side).triangle.points ∩
          Set.range (u.selectedChild otherSide).triangle.points) ∧
      ({(u.selectedChild otherSide).triangle.points 0,
        (u.selectedChild otherSide).triangle.points 2} : Set NVBPlane) ≠
        (Set.range (t.selectedChild side).triangle.points ∩
          Set.range (u.selectedChild otherSide).triangle.points) := by
  have hcommon : t.edgeMidpoint ∈
      Set.range (t.selectedChild side).triangle.points ∩
        Set.range (u.selectedChild otherSide).triangle.points := by
    constructor
    · exact ⟨1, t.selectedChild_points_one_eq_edgeMidpoint side⟩
    · exact ⟨1, (u.selectedChild_points_one_eq_edgeMidpoint otherSide).trans
        hmid.symm⟩
  constructor
  · intro heq
    exact t.edgeMidpoint_not_mem_selectedChild_refinement_edge side
      (heq ▸ hcommon)
  · intro heq
    have hnot := u.edgeMidpoint_not_mem_selectedChild_refinement_edge otherSide
    exact hnot (heq ▸ (hmid ▸ hcommon))

/-- The two children of one parent have a common untagged edge, hence
already satisfy the matching equivalence needed at the next generation. -/
theorem sibling_children_matching (t : TwoDimNVBTriangle) :
    (({t.leftChild.triangle.points 0,
        t.leftChild.triangle.points 2} : Set NVBPlane) =
      (Set.range t.leftChild.triangle.points ∩
        Set.range t.rightChild.triangle.points) ↔
     ({t.rightChild.triangle.points 0,
        t.rightChild.triangle.points 2} : Set NVBPlane) =
      (Set.range t.leftChild.triangle.points ∩
        Set.range t.rightChild.triangle.points)) := by
  obtain ⟨hleft, hright⟩ :=
    t.selectedChildren_matching_of_shared_parent_midpoint t rfl false true
  exact iff_of_false (by simpa [selectedChild] using hleft)
    (by simpa [selectedChild] using hright)

end TwoDimNVBTriangle

namespace PlaneNVBInitialV2

/-- The halves of an initial edge tagged on both corrected V2 roots are
untagged in every first-child pairing, exactly as the source states. -/
theorem uniformOne_shared_refinement_children_matching
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0,
        (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (side otherSide : Bool) :
    (({((a.val i).selectedChild side).triangle.points 0,
        ((a.val i).selectedChild side).triangle.points 2} : Set NVBPlane) =
      (Set.range ((a.val i).selectedChild side).triangle.points ∩
        Set.range ((a.val j).selectedChild otherSide).triangle.points) ↔
     ({((a.val j).selectedChild otherSide).triangle.points 0,
        ((a.val j).selectedChild otherSide).triangle.points 2} : Set NVBPlane) =
      (Set.range ((a.val i).selectedChild side).triangle.points ∩
        Set.range ((a.val j).selectedChild otherSide).triangle.points)) := by
  have hmid := a.uniformOne_shared_refinement_midpoint_eq i j hij hcard hi
  obtain ⟨hleft, hright⟩ :=
    (a.val i).selectedChildren_matching_of_shared_parent_midpoint
      (a.val j) hmid side otherSide
  exact iff_of_false hleft hright

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
