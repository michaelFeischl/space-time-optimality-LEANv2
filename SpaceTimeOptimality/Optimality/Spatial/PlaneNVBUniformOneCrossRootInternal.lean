module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneConformingInternal

/-!
# Cross-root geometry for the first planar NVB generation

These bounds reduce child intersections to the initial common face.
The remaining full-edge and vertex cases require a child-face classification.
-/

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

end TwoDimNVBTriangle

namespace PlaneNVBInitial

/-- Two children of distinct initial roots can intersect only on their
initial physical common face. -/
theorem crossRoot_child_inter_subset_initial_face
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
    (i j : Fin r) (hij : i ≠ j) (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ∩
        ((a.val j).selectedChild otherSide).triangle.closedInterior ⊆
      convexHull ℝ
        (Set.range (a.val i).triangle.points ∩
          Set.range (a.val j).triangle.points) := by
  rw [← a.property.2.2.1 i j hij]
  exact Set.inter_subset_inter
    ((a.val i).selectedChild_cell_subset side)
    ((a.val j).selectedChild_cell_subset otherSide)

/-- For a pair of roots with disjoint vertex sets, all four first-child
pairings have empty physical intersection. -/
theorem crossRoot_children_disjoint_of_no_common_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hvertices : Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points = ∅)
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ∩
      ((a.val j).selectedChild otherSide).triangle.closedInterior = ∅ := by
  apply Set.Subset.antisymm
  · simpa [hvertices] using
      a.crossRoot_child_inter_subset_initial_face i j hij side otherSide
  · exact Set.empty_subset _

/-- The distinct-root, vertex-disjoint case already satisfies the exact
physical face-to-face predicate, including distinctness of the child cells. -/
theorem crossRoot_children_conforming_of_no_common_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hvertices : Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points = ∅)
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let T := ((a.val i).selectedChild side).triangle
  let U := ((a.val j).selectedChild otherSide).triangle
  have hdisjoint : T.closedInterior ∩ U.closedInterior = ∅ :=
    a.crossRoot_children_disjoint_of_no_common_vertex i j hij hvertices side otherSide
  have hcommon : Set.range T.points ∩ Set.range U.points = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hx
      have hinside : x ∈ T.closedInterior ∩ U.closedInterior := by
        constructor
        · rw [← hp]
          exact T.point_mem_closedInterior p
        · rw [← hq]
          exact U.point_mem_closedInterior q
      rw [hdisjoint] at hinside
      exact hinside.elim
    · exact Set.empty_subset _
  constructor
  · intro heq
    have hinside : T.points 0 ∈ T.closedInterior ∩ U.closedInterior := by
      have hleft := T.point_mem_closedInterior 0
      exact ⟨hleft, heq ▸ hleft⟩
    rw [hdisjoint] at hinside
    exact hinside.elim
  · change T.closedInterior ∩ U.closedInterior =
      convexHull ℝ (Set.range T.points ∩ Set.range U.points)
    simpa [hcommon] using hdisjoint

end PlaneNVBInitial
end SpaceTimeOptimality.Optimality
