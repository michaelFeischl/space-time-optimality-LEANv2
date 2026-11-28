module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBLeftChild
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBRightChild
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Analysis.Convex.Combination

public section

open Affine

namespace SpaceTimeOptimality.Optimality

namespace TwoDimNVBTriangle

@[simp] theorem edgeMidpoint_eq_midpoint (t : TwoDimNVBTriangle) :
    t.edgeMidpoint = midpoint ℝ (t.triangle.points 0) (t.triangle.points 2) := by
  rfl

@[simp] theorem leftChild_kind (t : TwoDimNVBTriangle) :
    t.leftChild.kind = t.kind + 1 := by
  rfl

@[simp] theorem rightChild_kind (t : TwoDimNVBTriangle) :
    t.rightChild.kind = t.kind + 1 := by
  rfl

@[simp] theorem leftChild_points_zero (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.points 0 = t.triangle.points 0 := by
  rfl

@[simp] theorem leftChild_points_one (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.points 1 = t.edgeMidpoint := by
  rfl

@[simp] theorem leftChild_points_two (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.points 2 = t.triangle.points 1 := by
  rfl

@[simp] theorem rightChild_points_zero (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.points 0 = t.triangle.points 2 := by
  rfl

@[simp] theorem rightChild_points_one (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.points 1 = t.edgeMidpoint := by
  rfl

@[simp] theorem rightChild_points_two (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.points 2 = t.triangle.points 1 := by
  rfl

private theorem parent_vertex_mem (t : TwoDimNVBTriangle) (i : Fin 3) :
    t.triangle.points i ∈ t.triangle.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact subset_convexHull ℝ (Set.range t.triangle.points) ⟨i, rfl⟩

private theorem parent_midpoint_mem (t : TwoDimNVBTriangle) :
    t.edgeMidpoint ∈ t.triangle.closedInterior := by
  have hconv : Convex ℝ t.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hconv.segment_subset (t.parent_vertex_mem 0) (t.parent_vertex_mem 2)
    (midpoint_mem_segment _ _)

/-- Each closed first-child cell is contained in its parent cell. -/
theorem leftChild_cell_subset (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ⊆ t.triangle.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  apply convexHull_min
  · rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa using t.parent_vertex_mem 0
    · simpa using t.parent_midpoint_mem
    · simpa using t.parent_vertex_mem 1
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _

/-- Each closed second-child cell is contained in its parent cell. -/
theorem rightChild_cell_subset (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.closedInterior ⊆ t.triangle.closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  apply convexHull_min
  · rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa using t.parent_vertex_mem 2
    · simpa using t.parent_midpoint_mem
    · simpa using t.parent_vertex_mem 1
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _

end TwoDimNVBTriangle

end SpaceTimeOptimality.Optimality
