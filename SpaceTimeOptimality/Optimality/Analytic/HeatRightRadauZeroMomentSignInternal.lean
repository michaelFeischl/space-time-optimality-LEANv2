module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalSpanInternal

/-!
# A zero weighted moment forces both signs on the unit interval

This is the first sign-change step in the interior-root argument. It does not
claim an ordered family of roots.
-/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem heatRightRadauUnitInterval_restrict_pos_internal :
    0 < (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo 0 1) := by
  norm_num [Measure.restrict_apply, Real.volume_Ioo]

/-- A real integrable function with vanishing `(1-t)` weighted integral
cannot be strictly positive at every point of `(0,1)`. -/
theorem heatRightRadauZeroMoment_exists_nonpos_internal
    (f : ℝ → ℝ)
    (hf : Integrable (fun t => (1 - t) * f t)
      (volume.restrict (Ioo 0 1)))
    (hzero : (∫ t : ℝ, (1 - t) * f t
      ∂(volume.restrict (Ioo 0 1))) = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f t ≤ 0 := by
  by_contra h
  push Not at h
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t := by
    intro t ht
    exact h t ht
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun t => (1 - t) * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (hpos t ht).le
  have hsupport : Ioo (0 : ℝ) 1 ⊆
      Function.support (fun t => (1 - t) * f t) := by
    intro t ht
    exact ne_of_gt (mul_pos (sub_pos.mpr ht.2) (hpos t ht))
  have hmeasure : 0 < (volume.restrict (Ioo (0 : ℝ) 1))
      (Function.support (fun t => (1 - t) * f t)) :=
    lt_of_lt_of_le heatRightRadauUnitInterval_restrict_pos_internal
      (measure_mono hsupport)
  exact (ne_of_gt ((integral_pos_iff_support_of_nonneg_ae hnonneg hf).mpr hmeasure)) hzero

/-- The same zero moment also prevents strict negativity throughout `(0,1)`. -/
theorem heatRightRadauZeroMoment_exists_nonneg_internal
    (f : ℝ → ℝ)
    (hf : Integrable (fun t => (1 - t) * f t)
      (volume.restrict (Ioo 0 1)))
    (hzero : (∫ t : ℝ, (1 - t) * f t
      ∂(volume.restrict (Ioo 0 1))) = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t := by
  have hfun : (fun t : ℝ => (1 - t) * (-f t)) =
      -(fun t : ℝ => (1 - t) * f t) := by
    funext t
    simp only [Pi.neg_apply, mul_neg]
  have hnegInt : Integrable (fun t => (1 - t) * (-f t))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hfun]
    exact hf.neg
  have hnegZero : (∫ t : ℝ, (1 - t) * (-f t)
      ∂(volume.restrict (Ioo (0 : ℝ) 1))) = 0 := by
    rw [hfun]
    change (∫ t : ℝ, -((1 - t) * f t)
      ∂(volume.restrict (Ioo (0 : ℝ) 1))) = 0
    rw [integral_neg, hzero, neg_zero]
  obtain ⟨t, ht, hle⟩ :=
    heatRightRadauZeroMoment_exists_nonpos_internal (fun t => -f t) hnegInt hnegZero
  exact ⟨t, ht, by linarith⟩

end SpaceTimeOptimality.Optimality
