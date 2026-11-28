module
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewiseInterpolationWellDefined

/-! The chosen piecewise right-Radau interpolation on actual time slabs. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def TimePartition.rightRadauPiecewiseInterpolation
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ∀ i : Fin P.slabCount, ContinuousMap (P.slab i) E) :
    P.rightRadauPiecewisePolynomial j E :=
  Classical.choose (P.rightRadauPiecewiseInterpolation_existsUnique j E v)


end SpaceTimeOptimality.Optimality
