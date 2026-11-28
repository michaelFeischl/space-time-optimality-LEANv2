module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundaryTraceInternal

/-!
# Exact child versus unchanged-neighbor physical faces off a split edge
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- Splitting one parent across its first nonrefinement edge preserves the
exact physical common-face equation with an unchanged conforming neighbor. -/
theorem selectedChild_unsplit_first_nonrefinement_face
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hE : Set.range t.triangle.points ∩ Set.range u.triangle.points =
      {t.triangle.points 0, t.triangle.points 1})
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        u.triangle.closedInterior =
      convexHull ℝ
        (Set.range (t.selectedChild side).triangle.points ∩
          Set.range u.triangle.points) := by
  have hp0u : t.triangle.points 0 ∈ Set.range u.triangle.points := by
    have h : t.triangle.points 0 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points := by
      rw [hE]
      simp
    exact h.2
  have hp1u : t.triangle.points 1 ∈ Set.range u.triangle.points := by
    have h : t.triangle.points 1 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points := by
      rw [hE]
      simp
    exact h.2
  have hp2not : t.triangle.points 2 ∉ Set.range u.triangle.points := by
    intro hp2u
    have h : t.triangle.points 2 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points :=
      ⟨⟨2, rfl⟩, hp2u⟩
    rw [hE] at h
    rcases h with h20 | h21
    · exact (show (2 : Fin 3) ≠ 0 by decide)
        (t.triangle.independent.injective h20)
    · exact (show (2 : Fin 3) ≠ 1 by decide)
        (t.triangle.independent.injective h21)
  have hmidnot : t.edgeMidpoint ∉ Set.range u.triangle.points := by
    intro hmidu
    have hmidCell : t.edgeMidpoint ∈ u.triangle.closedInterior := by
      obtain ⟨i, hi⟩ := hmidu
      rw [← hi]
      exact u.triangle.point_mem_closedInterior i
    have hmidParent : t.edgeMidpoint ∈ t.triangle.closedInterior := by
      have hc : Convex ℝ t.triangle.closedInterior := by
        rw [← Affine.Simplex.convexHull_eq_closedInterior]
        exact convex_convexHull ℝ _
      apply hc.segment_subset
        (t.triangle.point_mem_closedInterior 0)
        (t.triangle.point_mem_closedInterior 2)
      rw [t.edgeMidpoint_eq_midpoint]
      exact midpoint_mem_segment _ _
    have hside : t.edgeMidpoint ∈
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
      rw [← convexHull_pair, ← hE, ← hface]
      exact ⟨hmidParent, hmidCell⟩
    exact t.midpoint_not_mem_first_parent_side hside
  have hleft : Set.range t.leftChild.triangle.points ∩
      Set.range u.triangle.points =
        {t.triangle.points 0, t.triangle.points 1} := by
    rw [t.leftChild_vertex_range]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hu⟩
      rcases hx with h0 | hm | h1
      · exact Or.inl h0
      · subst x
        exact (hmidnot hu).elim
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hp0u⟩
      · exact ⟨Or.inr (Or.inr rfl), hp1u⟩
  have hright : Set.range t.rightChild.triangle.points ∩
      Set.range u.triangle.points =
        {t.triangle.points 1} := by
    rw [t.rightChild_vertex_range]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hu⟩
      rcases hx with h2 | hm | h1
      · subst x
        exact (hp2not hu).elim
      · subst x
        exact (hmidnot hu).elim
      · exact h1
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hp1u⟩
  cases side
  · simpa [selectedChild, hleft, convexHull_pair] using
      t.selectedChild_inter_unsplit_first_nonrefinement_edge u hface hE false
  · simpa [selectedChild, hright] using
      t.selectedChild_inter_unsplit_first_nonrefinement_edge u hface hE true

/-- Splitting one parent across its second nonrefinement edge preserves the
exact physical common-face equation with an unchanged conforming neighbor. -/
theorem selectedChild_unsplit_second_nonrefinement_face
    (t u : TwoDimNVBTriangle)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hE : Set.range t.triangle.points ∩ Set.range u.triangle.points =
      {t.triangle.points 1, t.triangle.points 2})
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        u.triangle.closedInterior =
      convexHull ℝ
        (Set.range (t.selectedChild side).triangle.points ∩
          Set.range u.triangle.points) := by
  have hp1u : t.triangle.points 1 ∈ Set.range u.triangle.points := by
    have h : t.triangle.points 1 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points := by
      rw [hE]
      simp
    exact h.2
  have hp2u : t.triangle.points 2 ∈ Set.range u.triangle.points := by
    have h : t.triangle.points 2 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points := by
      rw [hE]
      simp
    exact h.2
  have hp0not : t.triangle.points 0 ∉ Set.range u.triangle.points := by
    intro hp0u
    have h : t.triangle.points 0 ∈
        Set.range t.triangle.points ∩ Set.range u.triangle.points :=
      ⟨⟨0, rfl⟩, hp0u⟩
    rw [hE] at h
    rcases h with h01 | h02
    · exact (show (0 : Fin 3) ≠ 1 by decide)
        (t.triangle.independent.injective h01)
    · exact (show (0 : Fin 3) ≠ 2 by decide)
        (t.triangle.independent.injective h02)
  have hmidnot : t.edgeMidpoint ∉ Set.range u.triangle.points := by
    intro hmidu
    have hmidCell : t.edgeMidpoint ∈ u.triangle.closedInterior := by
      obtain ⟨i, hi⟩ := hmidu
      rw [← hi]
      exact u.triangle.point_mem_closedInterior i
    have hmidParent : t.edgeMidpoint ∈ t.triangle.closedInterior := by
      have hc : Convex ℝ t.triangle.closedInterior := by
        rw [← Affine.Simplex.convexHull_eq_closedInterior]
        exact convex_convexHull ℝ _
      apply hc.segment_subset
        (t.triangle.point_mem_closedInterior 0)
        (t.triangle.point_mem_closedInterior 2)
      rw [t.edgeMidpoint_eq_midpoint]
      exact midpoint_mem_segment _ _
    have hside : t.edgeMidpoint ∈
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) := by
      rw [← convexHull_pair, ← hE, ← hface]
      exact ⟨hmidParent, hmidCell⟩
    exact t.midpoint_not_mem_second_parent_side hside
  have hleft : Set.range t.leftChild.triangle.points ∩
      Set.range u.triangle.points =
        {t.triangle.points 1} := by
    rw [t.leftChild_vertex_range]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hu⟩
      rcases hx with h0 | hm | h1
      · subst x
        exact (hp0not hu).elim
      · subst x
        exact (hmidnot hu).elim
      · exact h1
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hp1u⟩
  have hright : Set.range t.rightChild.triangle.points ∩
      Set.range u.triangle.points =
        {t.triangle.points 1, t.triangle.points 2} := by
    rw [t.rightChild_vertex_range]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hu⟩
      rcases hx with h2 | hm | h1
      · exact Or.inr h2
      · subst x
        exact (hmidnot hu).elim
      · exact Or.inl h1
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr rfl), hp1u⟩
      · exact ⟨Or.inl rfl, hp2u⟩
  cases side
  · simpa [selectedChild, hleft] using
      t.selectedChild_inter_unsplit_second_nonrefinement_edge u hface hE false
  · simpa [selectedChild, hright, convexHull_pair] using
      t.selectedChild_inter_unsplit_second_nonrefinement_edge u hface hE true

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
