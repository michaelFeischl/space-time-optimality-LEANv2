module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangle
public import Mathlib.Analysis.Convex.Join

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

namespace TwoDimNVBTriangle

private theorem segment_midpoint_union (a c : NVBPlane) :
    segment ℝ a c = segment ℝ a (midpoint ℝ a c) ∪ segment ℝ (midpoint ℝ a c) c := by
  ext x
  constructor
  · intro hx
    rw [segment_eq_image'] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    by_cases h : r ≤ (1 / 2 : ℝ)
    · left
      rw [segment_eq_image']
      refine ⟨2 * r, ⟨by linarith [hr.1], by linarith⟩, ?_⟩
      simp only [midpoint_eq_smul_add, smul_add, smul_sub, smul_smul]
      norm_num [invOf_eq_inv]
      module
    · right
      rw [segment_eq_image']
      refine ⟨2 * r - 1, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
      simp only [midpoint_eq_smul_add, smul_add, smul_sub, smul_smul]
      norm_num [invOf_eq_inv]
      module
  · rintro (hx | hx)
    · exact (convex_segment a c).segment_subset (left_mem_segment ℝ a c) (midpoint_mem_segment a c) hx
    · exact (convex_segment a c).segment_subset (midpoint_mem_segment a c) (right_mem_segment ℝ a c) hx

private theorem closedInterior_eq_convexHull_three (t : TwoDimNVBTriangle) :
    t.triangle.closedInterior =
      convexHull ℝ {t.triangle.points 0, t.triangle.points 2, t.triangle.points 1} := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- The two Stevenson children cover exactly the closed parent triangle. -/
theorem closedInterior_eq_children_union (t : TwoDimNVBTriangle) :
    t.triangle.closedInterior =
      t.leftChild.triangle.closedInterior ∪ t.rightChild.triangle.closedInterior := by
  rw [closedInterior_eq_convexHull_three t,
    closedInterior_eq_convexHull_three t.leftChild,
    closedInterior_eq_convexHull_three t.rightChild]
  simp only [leftChild_points_zero, leftChild_points_one, leftChild_points_two,
    rightChild_points_zero, rightChild_points_one, rightChild_points_two]
  rw [← convexJoin_segment_singleton (t.triangle.points 0) (t.triangle.points 2)
    (t.triangle.points 1)]
  rw [segment_midpoint_union, convexJoin_union_left]
  rw [convexJoin_segment_singleton, convexJoin_segment_singleton]
  rw [edgeMidpoint_eq_midpoint]
  congr 1
  all_goals
    apply congrArg (convexHull ℝ)
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- The exact refinement segment belongs to both closed child triangles. -/
theorem shared_segment_subset_children_inter (t : TwoDimNVBTriangle) :
    segment ℝ t.edgeMidpoint (t.triangle.points 1) ⊆
      t.leftChild.triangle.closedInterior ∩ t.rightChild.triangle.closedInterior := by
  apply subset_inter
  · have hconv : Convex ℝ t.leftChild.triangle.closedInterior := by
      rw [← Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    have hm : t.edgeMidpoint ∈ t.leftChild.triangle.closedInterior := by
      simpa only [leftChild_points_one] using t.leftChild.triangle.point_mem_closedInterior 1
    have hb : t.triangle.points 1 ∈ t.leftChild.triangle.closedInterior := by
      simpa only [leftChild_points_two] using t.leftChild.triangle.point_mem_closedInterior 2
    exact hconv.segment_subset hm hb
  · have hconv : Convex ℝ t.rightChild.triangle.closedInterior := by
      rw [← Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    have hm : t.edgeMidpoint ∈ t.rightChild.triangle.closedInterior := by
      simpa only [rightChild_points_one] using t.rightChild.triangle.point_mem_closedInterior 1
    have hb : t.triangle.points 1 ∈ t.rightChild.triangle.closedInterior := by
      simpa only [rightChild_points_two] using t.rightChild.triangle.point_mem_closedInterior 2
    exact hconv.segment_subset hm hb

end TwoDimNVBTriangle

end SpaceTimeOptimality.Optimality
