module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundaryFaceInternal

/-!
# A child cannot equal a distinct unchanged conforming neighbor cell
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem vertex_mem_common_of_mem_convexHull_common
    (u : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hE : E ⊆ Set.range u.triangle.points) (i : Fin 3)
    (hi : u.triangle.points i ∈ convexHull ℝ E) :
    u.triangle.points i ∈ E := by
  classical
  by_contra hnot
  have hsub : E ⊆ u.triangle.points '' (Set.univ \ {i}) := by
    intro x hx
    obtain ⟨j, rfl⟩ := hE hx
    have hji : j ≠ i := by
      intro h
      subst j
      exact hnot hx
    exact ⟨j, by simp [hji], rfl⟩
  have hspan : u.triangle.points i ∈
      affineSpan ℝ (u.triangle.points '' (Set.univ \ {i})) :=
    (affineSpan_mono ℝ hsub) (convexHull_subset_affineSpan E hi)
  exact (u.triangle.independent.notMem_affineSpan_sdiff i Set.univ) hspan

/-- If two distinct parent cells meet in exactly their common vertex hull,
neither selected child of the first parent can coincide with the complete
unchanged second parent cell. -/
theorem selectedChild_closedInterior_ne_unsplit_parent
    (t u : TwoDimNVBTriangle)
    (hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior)
    (hface : t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points))
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ≠
      u.triangle.closedInterior := by
  intro heq
  have hchildSub : (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
    cases side
    · simpa [selectedChild] using t.leftChild_cell_subset
    · simpa [selectedChild] using t.rightChild_cell_subset
  have huSub : u.triangle.closedInterior ⊆ t.triangle.closedInterior := by
    rw [← heq]
    exact hchildSub
  have hUface : u.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.triangle.points ∩ Set.range u.triangle.points) := by
    rw [Set.inter_eq_right.mpr huSub] at hface
    exact hface
  have hUrangeSub : Set.range u.triangle.points ⊆
      Set.range t.triangle.points ∩ Set.range u.triangle.points := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact vertex_mem_common_of_mem_convexHull_common u
      (Set.range t.triangle.points ∩ Set.range u.triangle.points)
      Set.inter_subset_right i (by
        rw [← hUface]
        exact u.triangle.point_mem_closedInterior i)
  have hsub : Set.range u.triangle.points ⊆ Set.range t.triangle.points :=
    hUrangeSub.trans Set.inter_subset_left
  have hrange : Set.range u.triangle.points = Set.range t.triangle.points :=
    u.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
  apply hdistinct
  rw [← Affine.Simplex.convexHull_eq_closedInterior,
    ← Affine.Simplex.convexHull_eq_closedInterior, hrange]

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
