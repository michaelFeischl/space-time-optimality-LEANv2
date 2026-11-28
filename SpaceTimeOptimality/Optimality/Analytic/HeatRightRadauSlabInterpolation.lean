module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationWellDefined

/-! The source's right-Radau interpolation on one actual time slab. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The unique degree-bounded polynomial function on an actual slab matching
the input at every selected physical right-Radau node. -/
noncomputable def TimePartition.rightRadauInterpolation
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ContinuousMap (P.slab s) Z) : P.rightRadauSlabPolynomial s j Z :=
  Classical.choose (P.rightRadauSlabInterpolation_existsUnique s j Z v)

end SpaceTimeOptimality.Optimality
