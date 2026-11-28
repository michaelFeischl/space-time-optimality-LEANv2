module
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPiecewiseInterpolation

/-! Complete characterization proof for the chosen piecewise interpolation. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

theorem rightRadauPiecewiseInterpolation_iff
    {tEnd : {t : ℝ // 0 < t}} {P : TimePartition tEnd}
    {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ∀ i : Fin P.slabCount, ContinuousMap (P.slab i) E}
    {w : P.rightRadauPiecewisePolynomial j E} :
    w = P.rightRadauPiecewiseInterpolation j E v ↔
      ∀ i : Fin P.slabCount,
        ∀ᵐ t ∂(volume.restrict (P.slab i)),
          ∀ ht : t ∈ P.slab i,
            (w.val : ℝ → E) t =
              (P.rightRadauInterpolation i j E (v i)).val ⟨t, ht⟩ := by
  let h := P.rightRadauPiecewiseInterpolation_existsUnique j E v
  change w = h.choose ↔ _
  constructor
  · intro hw
    rw [hw]
    exact h.choose_spec.left
  · intro hw
    exact h.unique hw h.choose_spec.left


end SpaceTimeOptimality.Optimality.Provider
