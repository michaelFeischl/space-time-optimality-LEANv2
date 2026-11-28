module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundaryDistinctInternal

/-!
# Split versus unchanged neighbor across empty or singleton parent faces
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem selectedChild_cell_subset_parent_small
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

/-- A split child and unchanged neighbor with no common parent vertex have
empty physical intersection and empty common child-vertex set. -/
theorem selectedChild_unsplit_of_no_common_parent_vertex
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (hempty : Set.range t.triangle.points ∩ Set.range u.triangle.points = ∅)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        u.triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          u.triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range u.triangle.points) := by
  let T := (t.selectedChild side).triangle
  let U := u.triangle
  have hdisjoint : T.closedInterior ∩ U.closedInterior = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hparent : x ∈ t.triangle.closedInterior ∩ u.triangle.closedInterior :=
        ⟨t.selectedChild_cell_subset_parent_small side hx.1, hx.2⟩
      rw [hface, hempty] at hparent
      simp at hparent
    · exact Set.empty_subset _
  have hcommon : Set.range T.points ∩ Set.range U.points = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hcell : x ∈ T.closedInterior ∩ U.closedInterior := by
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hx
        constructor
        · rw [← hi]
          exact T.point_mem_closedInterior i
        · rw [← hj]
          exact U.point_mem_closedInterior j
      rw [hdisjoint] at hcell
      exact hcell.elim
    · exact Set.empty_subset _
  refine ⟨t.selectedChild_closedInterior_ne_unsplit_parent u hdistinct hface side, ?_⟩
  change T.closedInterior ∩ U.closedInterior =
    convexHull ℝ (Set.range T.points ∩ Set.range U.points)
  simpa [hcommon] using hdisjoint

/-- A split child and unchanged neighbor whose parents share one vertex
meet exactly there when that vertex belongs to the child, and otherwise do
not meet. The physical intersection always equals the hull of actual shared
child and neighbor vertices. -/
theorem selectedChild_unsplit_of_one_common_parent_vertex
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (v : NVBPlane)
    (hvertex : Set.range t.triangle.points ∩ Set.range u.triangle.points = {v})
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
        u.triangle.closedInterior ∧
      (t.selectedChild side).triangle.closedInterior ∩
          u.triangle.closedInterior =
        convexHull ℝ
          (Set.range (t.selectedChild side).triangle.points ∩
            Set.range u.triangle.points) := by
  let T := (t.selectedChild side).triangle
  let U := u.triangle
  have hsubset : T.closedInterior ∩ U.closedInterior ⊆ {v} := by
    intro x hx
    have hparent : x ∈ t.triangle.closedInterior ∩ u.triangle.closedInterior :=
      ⟨t.selectedChild_cell_subset_parent_small side hx.1, hx.2⟩
    rw [hface, hvertex] at hparent
    simpa using hparent
  have hvroots : v ∈ Set.range t.triangle.points ∩
      Set.range u.triangle.points := by
    rw [hvertex]
    simp
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hvroots
  have hfaceChild : T.closedInterior ∩ U.closedInterior =
      convexHull ℝ (Set.range T.points ∩ Set.range U.points) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxv : x = v := Set.mem_singleton_iff.mp (hsubset hx)
      subst x
      have hvT : v ∈ Set.range T.points := by
        have htp : t.triangle.points p ∈ T.closedInterior := by
          simpa only [hp] using hx.1
        simpa only [hp] using
          (t.parent_vertex_mem_selectedChild_iff_vertex_v2 side p).mp htp
      have hvU : v ∈ Set.range U.points := ⟨q, hq⟩
      exact subset_convexHull ℝ _ ⟨hvT, hvU⟩
    · intro x hx
      constructor
      · have h := convexHull_mono (Set.inter_subset_left :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range T.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
      · have h := convexHull_mono (Set.inter_subset_right :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range U.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  exact ⟨t.selectedChild_closedInterior_ne_unsplit_parent u hdistinct hface side,
    hfaceChild⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
