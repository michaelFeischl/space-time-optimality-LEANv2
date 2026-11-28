module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabInterpolationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Degree-bounded vector polynomial functions on one actual half-open
right-Radau slab, with no values outside that slab. -/
def TimePartition.rightRadauSlabPolynomial
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  {f : ContinuousMap (P.slab s) Z //
    ∃ q : {q : PolynomialModule ℝ Z //
        ∀ m : ℕ, j + 1 < m → q.coeff m = 0},
      ∀ t : P.slab s, f t = PolynomialModule.eval t.val q.val}

end SpaceTimeOptimality.Optimality
