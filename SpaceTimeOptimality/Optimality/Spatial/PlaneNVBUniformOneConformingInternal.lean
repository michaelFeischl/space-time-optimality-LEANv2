module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationConformityInternal

/-!
# Geometric obligations for the first planar uniform NVB generation

The two children of a single tagged triangle meet in the physical segment
from the refinement midpoint to the opposite vertex. Cross-root incidence
from the matching-label condition is the remaining conformity obligation.
-/

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The first sibling cells intersect exactly in the convex hull of their common
physical vertices, the refinement midpoint and the opposite vertex. -/
theorem first_children_inter_eq_common_vertices (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩ t.rightChild.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.leftChild.triangle.points ∩
          Set.range t.rightChild.triangle.points) := by
  rw [t.children_closedInterior_inter_eq_shared_segment]
  have hvertex : Set.range t.leftChild.triangle.points ∩
        Set.range t.rightChild.triangle.points =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      fin_cases i
      · fin_cases j <;> simp_all
      · simp
      · simp
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
      · exact ⟨⟨2, by simp⟩, ⟨2, by simp⟩⟩
  rw [hvertex]
  exact (convexHull_pair t.edgeMidpoint (t.triangle.points 1)).symm

/-- The two first-generation sibling cells are physically distinct. -/
theorem first_children_closedInterior_ne (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ≠
      t.rightChild.triangle.closedInterior := by
  intro heq
  have hvertex : t.triangle.points 0 ∈
      t.leftChild.triangle.closedInterior := by
    simpa only [leftChild_points_zero] using
      t.leftChild.triangle.point_mem_closedInterior 0
  have hseg : t.triangle.points 0 ∈
      segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
    rw [← t.children_closedInterior_inter_eq_shared_segment]
    exact ⟨hvertex, heq ▸ hvertex⟩
  have hspan : t.triangle.points 0 ∈
      affineSpan ℝ {t.edgeMidpoint, t.triangle.points 1} := by
    rw [segment_eq_image] at hseg
    obtain ⟨s, _, hs⟩ := hseg
    rw [← hs]
    simpa only [AffineMap.lineMap_apply_module] using
      (AffineMap.lineMap_mem_affineSpan_pair (s : ℝ)
        t.edgeMidpoint (t.triangle.points 1))
  have himg : t.leftChild.triangle.points '' ({1, 2} : Set (Fin 3)) =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  rw [← himg, ← leftChild_points_zero] at hspan
  exact (show (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) by decide)
    ((t.leftChild.triangle.independent.mem_affineSpan_iff 0 {1, 2}).mp hspan)

/-- The complete physical conformity assertion for the two children of one root. -/
theorem first_children_are_conforming (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ≠
        t.rightChild.triangle.closedInterior ∧
      t.leftChild.triangle.closedInterior ∩
          t.rightChild.triangle.closedInterior =
        convexHull ℝ
          (Set.range t.leftChild.triangle.points ∩
            Set.range t.rightChild.triangle.points) :=
  ⟨t.first_children_closedInterior_ne,
    t.first_children_inter_eq_common_vertices⟩

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
