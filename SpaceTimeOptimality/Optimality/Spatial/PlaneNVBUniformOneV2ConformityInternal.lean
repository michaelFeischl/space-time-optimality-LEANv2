module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2UniformOne
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildIntersection

/-!
# First uniform planar V2 generation: proved prerequisites

The corrected initial matching field makes the two parent edge midpoints
agree whenever the common root edge is a refinement edge. Exact child-face
classification across that edge remains a separate geometric obligation.
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBRawForestMeshV2

/-- The selected first-generation histories are exactly two per root. -/
theorem uniformOne_leafNodes {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) :
    (uniformOne a).leafNodes =
      (List.finRange r).flatMap fun i =>
        [⟨i, [false]⟩, ⟨i, [true]⟩] := by
  simp [uniformOne, leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes,
    PlaneNVBNode.leafNodes, PlaneNVBNode.child]

/-- The raw first uniform V2 generation covers the closed domain. -/
theorem uniformOne_closed_cells_cover {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) :
    (⋃ node ∈ (uniformOne a).leafNodes,
      (a.nodeTriangle node).triangle.closedInterior) = closure Ω :=
  (uniformOne a).leafNodes_closed_cells_cover

end PlaneNVBRawForestMeshV2

namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset_v2 (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

end TwoDimNVBTriangle

namespace PlaneNVBInitialV2

/-- Distinct-root first children meet only inside their initial common face. -/
theorem uniformOne_child_inter_subset_initial_face
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ∩
        ((a.val j).selectedChild otherSide).triangle.closedInterior ⊆
      convexHull ℝ
        (Set.range (a.val i).triangle.points ∩
          Set.range (a.val j).triangle.points) := by
  rw [← a.property.2.2.1 i j hij]
  exact Set.inter_subset_inter
    ((a.val i).selectedChild_cell_subset_v2 side)
    ((a.val j).selectedChild_cell_subset_v2 otherSide)

/-- If two corrected initial roots have no common vertex, their first
children are disjoint and satisfy the exact physical conformity equation. -/
theorem uniformOne_children_conforming_of_no_common_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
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
  have hdisjoint : T.closedInterior ∩ U.closedInterior = ∅ := by
    apply Set.Subset.antisymm
    · simpa [hvertices] using
        a.uniformOne_child_inter_subset_initial_face i j hij side otherSide
    · exact Set.empty_subset _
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

/-- The corrected V2 field supplies the actual matching equivalence, under
distinct-root and full-common-edge hypotheses. -/
theorem uniformOne_matching_refinement_edge
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2) :
    ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
        (Set.range (a.val i).triangle.points ∩
          Set.range (a.val j).triangle.points) ↔
      ({(a.val j).triangle.points 0, (a.val j).triangle.points 2} : Set NVBPlane) =
        (Set.range (a.val i).triangle.points ∩
          Set.range (a.val j).triangle.points) :=
  a.property.2.2.2.2 i j hij hcard

private theorem midpoint_eq_of_pair_eq (x y z w : NVBPlane)
    (h : ({x, y} : Set NVBPlane) = {z, w}) :
    midpoint ℝ x y = midpoint ℝ z w := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact midpoint_comm _ _

/-- If the shared initial full edge is the refinement edge on one side,
the V2 matching field makes both children use the same physical midpoint. -/
theorem uniformOne_shared_refinement_midpoint_eq
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points)) :
    (a.val i).edgeMidpoint = (a.val j).edgeMidpoint := by
  have hj := (a.uniformOne_matching_refinement_edge i j hij hcard).mp hi
  rw [TwoDimNVBTriangle.edgeMidpoint_eq_midpoint,
    TwoDimNVBTriangle.edgeMidpoint_eq_midpoint]
  exact midpoint_eq_of_pair_eq _ _ _ _ (hi.trans hj.symm)

end PlaneNVBInitialV2

end SpaceTimeOptimality.Optimality
