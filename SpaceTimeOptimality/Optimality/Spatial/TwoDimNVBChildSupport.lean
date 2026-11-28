module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBEdgeMidpoint
public import Mathlib.Analysis.Convex.Combination

public section

open Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

theorem midpoint_collinear (t : TwoDimNVBTriangle) :
    Collinear ℝ {t.triangle.points 0, t.triangle.points 2, t.edgeMidpoint} := by
  have hm : t.edgeMidpoint ∈ line[ℝ, t.triangle.points 0, t.triangle.points 2] := by
    exact AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) _ _
  have hc := collinear_insert_of_mem_affineSpan_pair hm
  convert hc using 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem midpoint_ne_left (t : TwoDimNVBTriangle) :
    t.triangle.points 0 ≠ t.edgeMidpoint := by
  have hne : t.triangle.points 0 ≠ t.triangle.points 2 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (t.triangle.independent.injective h)
  intro h
  apply hne
  exact (midpoint_eq_left_iff (R := ℝ)).mp h.symm

theorem midpoint_ne_right (t : TwoDimNVBTriangle) :
    t.triangle.points 2 ≠ t.edgeMidpoint := by
  have hne : t.triangle.points 0 ≠ t.triangle.points 2 := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (t.triangle.independent.injective h)
  intro h
  apply hne
  exact (midpoint_eq_right_iff (R := ℝ)).mp h.symm

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
