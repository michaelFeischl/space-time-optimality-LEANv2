module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Cauchy-Schwarz for the integral of a real `L²` function on a finite measure space. -/
private theorem sq_integral_le_measure_mul_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * (∫ x, f x ^ 2 ∂μ) := by
  have h1 : MemLp (fun _ : α => (1 : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).2 (by simp)
  let F : Lp ℝ 2 μ := hf.toLp f
  let U : Lp ℝ 2 μ := h1.toLp (fun _ => 1)
  have hinner : inner ℝ F U = ∫ x, f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, h1.coeFn_toLp] with x hfx hux
    simp only [F, U] at hfx hux ⊢
    simp only [hfx, hux, Real.inner_apply, mul_one]
  have hnormF : ‖F‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hfx
    simp only [F] at hfx ⊢
    simp only [hfx, Real.inner_apply, pow_two]
  have hnormU : ‖U‖ ^ 2 = μ.real Set.univ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (∫ x, inner ℝ (U x) (U x) ∂μ) = ∫ _x, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h1.coeFn_toLp] with x hux
      simp only [U] at hux ⊢
      simp only [hux, Real.inner_apply, mul_one]
    rw [hcongr]
    simp
  have hcs := abs_real_inner_le_norm F U
  rw [hinner] at hcs
  have hs : (∫ x, f x ∂μ) ^ 2 ≤ (‖F‖ * ‖U‖) ^ 2 := by
    rw [sq_le_sq]
    simpa only [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hcs
  calc
    (∫ x, f x ∂μ) ^ 2 ≤ (‖F‖ * ‖U‖) ^ 2 := hs
    _ = μ.real Set.univ * (∫ x, f x ^ 2 ∂μ) := by
      rw [mul_pow, hnormF, hnormU, mul_comm]

/-- An interval `L²` estimate from the fundamental theorem of calculus.
The endpoint condition is the one satisfied by compactly supported fibers. -/
theorem intervalIntegralSqLeWidthSqIntegralDerivSq
    {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hfa : f a = 0) :
    (∫ t in Set.Icc a b, f t ^ 2 ∂volume) ≤
      (b - a) ^ 2 *
        (∫ t in Set.Icc a b, (deriv f t) ^ 2 ∂volume) := by
  have hdcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hderivsq_int : IntegrableOn (fun t => (deriv f t) ^ 2) (Set.Icc a b) volume :=
    (hdcont.pow 2).locallyIntegrable.integrableOn_isCompact isCompact_Icc
  let D : ℝ := ∫ t in Set.Icc a b, (deriv f t) ^ 2 ∂volume
  have hDge : 0 ≤ D := integral_nonneg (fun t => sq_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) : f t ^ 2 ≤ (b - a) * D := by
    have hat : a ≤ t := ht.1
    have htb : t ≤ b := ht.2
    have hderivsq_int_t : IntegrableOn (fun x => (deriv f x) ^ 2)
        (Set.Icc a t) volume :=
      (hdcont.pow 2).locallyIntegrable.integrableOn_isCompact isCompact_Icc
    have hderiv_mem : MemLp (deriv f) 2 (volume.restrict (Set.Icc a t)) :=
      (memLp_two_iff_integrable_sq hdcont.aestronglyMeasurable).2 hderivsq_int_t
    have hFTC : (∫ x in Set.Icc a t, deriv f x ∂volume) = f t := by
      rw [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le hat]
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hf.differentiable (by simp) x)
        (hdcont.intervalIntegrable a t), hfa, sub_zero]
    have hmeasure : (volume.restrict (Set.Icc a t)).real Set.univ = t - a := by
      simp [Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hat)]
    have hcs := sq_integral_le_measure_mul_integral_sq hderiv_mem
    change (∫ x in Set.Icc a t, deriv f x ∂volume) ^ 2 ≤
      (volume.restrict (Set.Icc a t)).real Set.univ *
        (∫ x in Set.Icc a t, (deriv f x) ^ 2 ∂volume) at hcs
    rw [hmeasure, hFTC] at hcs
    have hIle : (∫ x in Set.Icc a t, (deriv f x) ^ 2 ∂volume) ≤ D := by
      exact setIntegral_mono_set hderivsq_int
        (Filter.Eventually.of_forall (fun x => sq_nonneg (deriv f x)))
        (Filter.Eventually.of_forall (fun x hx =>
          Set.Icc_subset_Icc le_rfl htb hx))
    calc
      f t ^ 2 ≤ (t - a) *
        (∫ x in Set.Icc a t, (deriv f x) ^ 2 ∂volume) := hcs
      _ ≤ (t - a) * D := mul_le_mul_of_nonneg_left hIle (sub_nonneg.mpr hat)
      _ ≤ (b - a) * D :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right htb a) hDge
  have hfsq_int : IntegrableOn (fun t => f t ^ 2) (Set.Icc a b) volume :=
    (hf.continuous.pow 2).locallyIntegrable.integrableOn_isCompact isCompact_Icc
  have hmono : (∫ t in Set.Icc a b, f t ^ 2 ∂volume) ≤
      ∫ _t in Set.Icc a b, (b - a) * D ∂volume := by
    exact setIntegral_mono_on hfsq_int (by exact integrable_const _) measurableSet_Icc hpoint
  calc
    (∫ t in Set.Icc a b, f t ^ 2 ∂volume) ≤
        ∫ _t in Set.Icc a b, (b - a) * D ∂volume := hmono
    _ = (b - a) ^ 2 * D := by
      simp [Real.volume_Icc, measureReal_def,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      ring

end SpaceTimeOptimality.Optimality.Provider
