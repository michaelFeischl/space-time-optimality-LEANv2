module
public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauPiecewiseInterpolationCharacterization

/-! Complete all-candidate characterization of piecewise right-Radau interpolation. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.rightRadauPiecewiseInterpolation_iff
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ∀ i : Fin P.slabCount, ContinuousMap (P.slab i) E)
    (w : P.rightRadauPiecewisePolynomial j E) :
    w = P.rightRadauPiecewiseInterpolation j E v ↔
      ∀ i : Fin P.slabCount,
        ∀ᵐ t ∂(volume.restrict (P.slab i)),
          ∀ ht : t ∈ P.slab i,
            (w.val : ℝ → E) t =
              (P.rightRadauInterpolation i j E (v i)).val ⟨t, ht⟩ :=

by exact SpaceTimeOptimality.Optimality.Provider.rightRadauPiecewiseInterpolation_iff

end SpaceTimeOptimality.Optimality

