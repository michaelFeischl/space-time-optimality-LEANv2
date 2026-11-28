module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalSpanInternal
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Positive weighted square integral for every nonzero real polynomial

This fact is the strict-positive contradiction needed to rule out repeated
roots in the right-Radau orthogonal polynomial.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauWeightedPolySquare_pos_internal
    (p : ℝ[X]) (hp : p ≠ 0) :
    0 < ∫ t : ℝ, (1 - t) * (p.eval t) ^ 2
      ∂(volume.restrict (Ioo 0 1)) := by
  let f : ℝ → ℝ := fun t => (1 - t) * (p.eval t) ^ 2
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hIntIcc : IntegrableOn f (Icc 0 1) volume :=
    hfcont.continuousOn.integrableOn_compact isCompact_Icc
  have hInt : Integrable f (volume.restrict (Ioo 0 1)) :=
    hIntIcc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [f]
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
  have hpos : 0 < ∫ t : ℝ, f t ∂(volume.restrict (Ioo 0 1)) := by
    by_contra hnot
    have hzero : (∫ t : ℝ, f t ∂(volume.restrict (Ioo 0 1))) = 0 :=
      le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hnonneg)
    have hAEzero : ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), p.eval t = 0 := by
      have hAEq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hzero
      filter_upwards [hAEq, ae_restrict_mem measurableSet_Ioo] with t hft ht
      have hweight : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hft).resolve_left hweight)
    have hEqOn : EqOn (fun t : ℝ => p.eval t) (fun _ => 0) (Ioo 0 1) :=
      Measure.eqOn_open_of_ae_eq hAEzero isOpen_Ioo
        p.continuous.continuousOn continuousOn_const
    have hinf : ({t : ℝ | p.IsRoot t}).Infinite :=
      (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono (by
        intro t ht
        exact hEqOn ht)
    exact hp (p.eq_zero_of_infinite_isRoot hinf)
  simpa only [f] using hpos

end SpaceTimeOptimality.Optimality
