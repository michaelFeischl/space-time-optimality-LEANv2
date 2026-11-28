module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2NonrefinementEdgeInternal

/-!
# Conformity of the first simultaneous planar V2 bisection generation
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitialV2

/-- Distinct V2 root triangles share at most two physical vertices. -/
theorem distinct_root_common_vertices_ncard_lt_three
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) :
    (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard < 3 := by
  let E := Set.range (a.val i).triangle.points ∩
    Set.range (a.val j).triangle.points
  have hproper : E ⊂ Set.range (a.val i).triangle.points := by
    apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · exact Set.inter_subset_left
    · intro heq
      have hsub : Set.range (a.val i).triangle.points ⊆
          Set.range (a.val j).triangle.points := by
        rw [← heq]
        exact Set.inter_subset_right
      have hrange : Set.range (a.val i).triangle.points =
          Set.range (a.val j).triangle.points :=
        (a.val i).triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
      have hcells : (a.val i).triangle.closedInterior =
          (a.val j).triangle.closedInterior := by
        rw [← Affine.Simplex.convexHull_eq_closedInterior,
          ← Affine.Simplex.convexHull_eq_closedInterior, hrange]
      exact (a.property.2.2.2.1 i j hij) hcells
  have hcard : (Set.range (a.val i).triangle.points).ncard = 3 := by
    rw [Set.ncard_range_of_injective (a.val i).triangle.independent.injective]
    norm_num
  simpa only [hcard] using Set.ncard_lt_ncard hproper

/-- All distinct-root first-child pairings satisfy the exact V2 physical
face-to-face predicate. -/
theorem uniformOne_crossRoot_children_conforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let E := Set.range (a.val i).triangle.points ∩
    Set.range (a.val j).triangle.points
  have hlt : E.ncard < 3 := a.distinct_root_common_vertices_ncard_lt_three i j hij
  interval_cases hcard : E.ncard
  · have hE : E = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hcard
    exact a.uniformOne_children_conforming_of_no_common_vertex
      i j hij hE side otherSide
  · obtain ⟨v, hE⟩ := Set.ncard_eq_one.mp hcard
    exact a.uniformOne_children_conforming_of_one_common_vertex
      i j hij v hE side otherSide
  · by_cases hi : ({(a.val i).triangle.points 0,
        (a.val i).triangle.points 2} : Set NVBPlane) = E
    · exact a.uniformOne_shared_refinement_children_conforming
        i j hij hcard hi side otherSide
    · exact a.uniformOne_shared_nonrefinement_children_conforming
        i j hij hcard hi side otherSide

end PlaneNVBInitialV2

namespace PlaneNVBRawForestMeshV2

private theorem uniformOne_leaf_node_iff
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) :
    node ∈ (uniformOne a).leafNodes ↔
      ∃ (i : Fin r) (side : Bool), node = ⟨i, [side]⟩ := by
  rw [uniformOne_leafNodes]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    simp at hi
    rcases hi with hi | hi
    · exact ⟨i, false, hi⟩
    · exact ⟨i, true, hi⟩
  · rintro ⟨i, side, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    cases side <;> simp

/-- The first simultaneous split of every corrected V2 root is physically
face-to-face conforming for all distinct selected leaf histories. -/
theorem uniformOne_isConforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    (uniformOne a).IsConforming := by
  intro node hnode other hother hne
  obtain ⟨i, side, rfl⟩ := (uniformOne_leaf_node_iff a node).mp hnode
  obtain ⟨j, otherSide, rfl⟩ := (uniformOne_leaf_node_iff a other).mp hother
  change ((a.val i).selectedChild side).triangle.closedInterior ≠
      ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
    ((a.val i).selectedChild side).triangle.closedInterior ∩
        ((a.val j).selectedChild otherSide).triangle.closedInterior =
      convexHull ℝ
        (Set.range ((a.val i).selectedChild side).triangle.points ∩
          Set.range ((a.val j).selectedChild otherSide).triangle.points)
  by_cases hij : i = j
  · subst j
    cases side <;> cases otherSide
    · exact (hne rfl).elim
    · exact (a.val i).first_children_are_conforming_v2
    · have h := (a.val i).first_children_are_conforming_v2
      constructor
      · exact h.1.symm
      · calc
          (a.val i).rightChild.triangle.closedInterior ∩
              (a.val i).leftChild.triangle.closedInterior =
            (a.val i).leftChild.triangle.closedInterior ∩
              (a.val i).rightChild.triangle.closedInterior := Set.inter_comm _ _
          _ = convexHull ℝ
              (Set.range (a.val i).leftChild.triangle.points ∩
                Set.range (a.val i).rightChild.triangle.points) := h.2
          _ = convexHull ℝ
              (Set.range (a.val i).rightChild.triangle.points ∩
                Set.range (a.val i).leftChild.triangle.points) := by rw [Set.inter_comm]
    · exact (hne rfl).elim
  · exact a.uniformOne_crossRoot_children_conforming i j hij side otherSide

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
