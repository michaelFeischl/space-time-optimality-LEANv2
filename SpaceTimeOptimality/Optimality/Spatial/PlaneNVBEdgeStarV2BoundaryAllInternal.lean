module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundarySmallFaceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundaryFaceInternal

/-!
# Exact split versus unchanged-neighbor conformity off the split edge
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem two_vertices_are_parent_edge_boundary
    (t : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hsub : E ⊆ Set.range t.triangle.points) (hcard : E.ncard = 2) :
    E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 0, t.triangle.points 2} ∨
      E = {t.triangle.points 1, t.triangle.points 2} := by
  obtain ⟨x, y, hxy, hE⟩ := Set.ncard_eq_two.mp hcard
  rw [hE] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub (by simp : x ∈ ({x, y} : Set NVBPlane))
  obtain ⟨j, hj⟩ := hsub (by simp : y ∈ ({x, y} : Set NVBPlane))
  subst x
  subst y
  fin_cases i <;> fin_cases j <;> simp_all [Set.pair_comm]
  all_goals exact Or.inl (Set.pair_comm _ _)

/-- If a conforming neighboring parent does not contain the entire split
edge, each selected child remains physically face-to-face conforming with
that unchanged neighbor, including cell distinctness. This is the exact
boundary pair condition for a completed edge-star split. -/
theorem selectedChild_unsplit_conforming_of_not_incident
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hnotincident :
      ¬ segment ℝ (t.triangle.points 0) (t.triangle.points 2) ⊆
        u.triangle.closedInterior)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        u.triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          u.triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range u.triangle.points) := by
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hproper : E ⊂ Set.range t.triangle.points := by
    apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · exact Set.inter_subset_left
    · intro heq
      have hsub : Set.range t.triangle.points ⊆ Set.range u.triangle.points := by
        rw [← heq]
        exact Set.inter_subset_right
      have hrange : Set.range t.triangle.points = Set.range u.triangle.points :=
        t.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
      apply hdistinct
      rw [← Affine.Simplex.convexHull_eq_closedInterior,
        ← Affine.Simplex.convexHull_eq_closedInterior, hrange]
  have hcard : (Set.range t.triangle.points).ncard = 3 := by
    rw [Set.ncard_range_of_injective t.triangle.independent.injective]
    norm_num
  have hlt : E.ncard < 3 := by
    simpa only [hcard] using Set.ncard_lt_ncard hproper
  interval_cases hEcard : E.ncard
  · have hE : E = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hEcard
    exact t.selectedChild_unsplit_of_no_common_parent_vertex u
      hdistinct hface hE side
  · obtain ⟨v, hE⟩ := Set.ncard_eq_one.mp hEcard
    exact t.selectedChild_unsplit_of_one_common_parent_vertex u
      hdistinct hface v hE side
  · rcases t.two_vertices_are_parent_edge_boundary E Set.inter_subset_left hEcard with
      hfirst | href | hsecond
    · exact ⟨t.selectedChild_closedInterior_ne_unsplit_parent u hdistinct hface side,
        t.selectedChild_unsplit_first_nonrefinement_face u hface hfirst side⟩
    · exfalso
      apply hnotincident
      have hshared : t.triangle.closedInterior ∩ u.triangle.closedInterior =
          segment ℝ (t.triangle.points 0) (t.triangle.points 2) := by
        rw [hface]
        change convexHull ℝ E = _
        rw [href, convexHull_pair]
      rw [← hshared]
      exact Set.inter_subset_right
    · exact ⟨t.selectedChild_closedInterior_ne_unsplit_parent u hdistinct hface side,
        t.selectedChild_unsplit_second_nonrefinement_face u hface hsecond side⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
