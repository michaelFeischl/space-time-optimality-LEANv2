module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauNoRepeatedRootInternal
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A zero weighted square test forces a root

This is the sign step for the Radau root-count induction: a nonzero polynomial
square cannot conceal a continuous quotient of fixed nonzero sign from the
weighted integral.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem weightedSquareTest_no_zero_of_pos
    (q s : ℝ[X]) (hq : q ≠ 0)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < s.eval t)
    (hzero : (∫ t : ℝ, (1 - t) * (q.eval t) ^ 2 * s.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0) : False := by
  let f : ℝ → ℝ := fun t => (1 - t) * (q.eval t) ^ 2 * s.eval t
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hInt : Integrable f (volume.restrict (Ioo 0 1)) :=
    (hfcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [f]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _))
      (hs t ht).le
  have hzero' : (∫ t : ℝ, f t ∂(volume.restrict (Ioo 0 1))) = 0 := hzero
  have hAEzero : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), q.eval t = 0 := by
    have hAEq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hInt).mp hzero'
    filter_upwards [hAEq, ae_restrict_mem measurableSet_Ioo] with t hft ht
    have hw : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
    have hsne : s.eval t ≠ 0 := ne_of_gt (hs t ht)
    have hsq : (q.eval t) ^ 2 = 0 := by
      have hh : (1 - t) * (q.eval t) ^ 2 = 0 :=
        (mul_eq_zero.mp hft).resolve_right hsne
      exact (mul_eq_zero.mp hh).resolve_left hw
    exact eq_zero_of_pow_eq_zero hsq
  have hEqOn : EqOn (fun t : ℝ => q.eval t) (fun _ => 0) (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hAEzero isOpen_Ioo
      q.continuous.continuousOn continuousOn_const
  have hinf : ({t : ℝ | q.IsRoot t}).Infinite :=
    (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono (by
      intro t ht
      exact hEqOn ht)
  exact hq (q.eq_zero_of_infinite_isRoot hinf)

/-- If a nonzero polynomial square times another polynomial has zero
`(1-t)`-weighted integral, the other polynomial vanishes inside `(0,1)`. -/
theorem heatRightRadauWeightedSquareTest_exists_root_internal
    (q s : ℝ[X]) (hq : q ≠ 0)
    (hzero : (∫ t : ℝ, (1 - t) * (q.eval t) ^ 2 * s.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, s.eval t = 0 := by
  by_contra hroot
  push Not at hroot
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hcenter : s.eval (1 / 2 : ℝ) ≠ 0 := hroot _ hmid
  have hsign : (∀ t ∈ Ioo (0 : ℝ) 1, 0 < s.eval t) ∨
      (∀ t ∈ Ioo (0 : ℝ) 1, s.eval t < 0) := by
    rcases lt_or_gt_of_ne hcenter with hneg | hpos
    · right
      intro t ht
      by_contra hnot
      have hmem : (0 : ℝ) ∈ Icc (s.eval (1 / 2 : ℝ)) (s.eval t) :=
        ⟨hneg.le, le_of_not_gt hnot⟩
      obtain ⟨z, hz, hz0⟩ :=
        isPreconnected_Ioo.intermediate_value hmid ht s.continuous.continuousOn hmem
      exact hroot z hz hz0
    · left
      intro t ht
      by_contra hnot
      have hmem : (0 : ℝ) ∈ Icc (s.eval t) (s.eval (1 / 2 : ℝ)) :=
        ⟨le_of_not_gt hnot, hpos.le⟩
      obtain ⟨z, hz, hz0⟩ :=
        isPreconnected_Ioo.intermediate_value ht hmid s.continuous.continuousOn hmem
      exact hroot z hz hz0
  rcases hsign with hpos | hneg
  · exact weightedSquareTest_no_zero_of_pos q s hq hpos hzero
  · have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (-s).eval t := by
      intro t ht
      simpa only [eval_neg] using neg_pos.mpr (hneg t ht)
    have hzeroNeg : (∫ t : ℝ, (1 - t) * (q.eval t) ^ 2 * (-s).eval t
        ∂(volume.restrict (Ioo 0 1))) = 0 := by
      have hfun : (fun t : ℝ => (1 - t) * (q.eval t) ^ 2 * (-s).eval t) =
          -(fun t : ℝ => (1 - t) * (q.eval t) ^ 2 * s.eval t) := by
        funext t
        simp only [eval_neg, Pi.neg_apply]
        ring
      rw [hfun]
      change (∫ t : ℝ, -((1 - t) * (q.eval t) ^ 2 * s.eval t)
        ∂(volume.restrict (Ioo 0 1))) = 0
      rw [integral_neg, hzero, neg_zero]
    exact weightedSquareTest_no_zero_of_pos q (-s) hq hpos hzeroNeg

end SpaceTimeOptimality.Optimality
