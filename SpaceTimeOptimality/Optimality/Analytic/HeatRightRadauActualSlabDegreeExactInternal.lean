module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineDegreeExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabLowExactInternal

/-!
# Scalar quadrature degree transport on an actual time slab

This combines the positive affine change of variable with the exact
half-open `TimePartition.slab` integral bridge. Higher exactness on the unit
interval is an explicit input; this lemma does not assume it globally.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.rightRadau_slab_degree_exact_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) {k N : ℕ} (r ω : Fin k → ℝ)
    (hunit : ∀ q : ℝ[X], q.natDegree ≤ N →
      (∫ x : ℝ, q.eval x ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin k, ω i * q.eval (r i)) :
    ∀ q : ℝ[X], q.natDegree ≤ N →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (P.slab s))) =
        ∑ i : Fin k,
          ((P.cut s.succ - P.cut s.castSucc) * ω i) *
            q.eval (P.cut s.castSucc +
              (P.cut s.succ - P.cut s.castSucc) * r i) := by
  intro q hq
  rw [P.rightRadau_slab_integral_eq_interval_internal s q]
  exact heatRightRadau_affine_degree_exact_internal
    _ _ (P.cut_strictMono s.castSucc_lt_succ) r ω hunit q hq

end SpaceTimeOptimality.Optimality
