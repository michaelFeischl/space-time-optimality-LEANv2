module

public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonHalfUnit
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonNextKind
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonLeftPerm
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonRightPerm
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonLeftUnordered
public import SpaceTimeOptimality.Optimality.Spatial.HDStevensonRightUnordered
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

theorem leftUnordered_points {n : ℕ} (s : Affine.Simplex ℝ (HDPoint n) n)
    (i : Fin (n + 1)) :
    (leftUnordered s).points i =
      if i = Fin.last n then midpoint ℝ (s.points 0) (s.points (Fin.last n))
      else s.points i := by
  by_cases hi : i = Fin.last n
  · simp [leftUnordered, hi, halfUnit, midpoint, invOf_eq_inv]
  · simp [leftUnordered, hi]

theorem rightUnordered_points {n : ℕ} (s : Affine.Simplex ℝ (HDPoint n) n)
    (i : Fin (n + 1)) :
    (rightUnordered s).points i =
      if i = 0 then midpoint ℝ (s.points 0) (s.points (Fin.last n))
      else s.points i := by
  by_cases hi : i = 0
  · subst i
    change AffineMap.lineMap (s.points (Fin.last n)) (s.points 0) (1 / 2 : ℝ) =
      midpoint ℝ (s.points 0) (s.points (Fin.last n))
    rw [midpoint_comm]
    simp [midpoint, invOf_eq_inv, one_div]
  · simp [rightUnordered, hi]

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
