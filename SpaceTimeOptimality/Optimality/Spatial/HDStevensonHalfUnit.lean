module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

noncomputable def halfUnit : Units ℝ := Units.mk0 (1 / 2 : ℝ) (by norm_num)

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
