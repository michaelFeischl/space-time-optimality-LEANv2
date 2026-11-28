module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauPiecewiseInterpolationWellDefined

/-! Unique global L² class from the actual-slab right-Radau interpolants. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Slabwise continuous data have one global piecewise polynomial L² class
whose restriction agrees almost everywhere with each selected local Radau interpolant. -/
theorem TimePartition.rightRadauPiecewiseInterpolation_existsUnique
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ∀ i : Fin P.slabCount, ContinuousMap (P.slab i) E) :
    ∃! w : P.rightRadauPiecewisePolynomial j E,
      ∀ i : Fin P.slabCount,
        ∀ᵐ t ∂(volume.restrict (P.slab i)),
          ∀ ht : t ∈ P.slab i,
            (w.val : ℝ → E) t =
              (P.rightRadauInterpolation i j E (v i)).val ⟨t, ht⟩ :=

by exact SpaceTimeOptimality.Optimality.Provider.rightRadauPiecewiseInterpolation_existsUnique

end SpaceTimeOptimality.Optimality

