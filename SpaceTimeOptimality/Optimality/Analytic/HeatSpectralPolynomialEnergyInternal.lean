module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralAffineCorrectionInternal

/-! Nonnegativity and addition of actual polynomial modal graph energies. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem integral_square_add_le (a b : ℝ) (hab : a ≤ b) (P Q : ℝ[X]) :
    (∫ t in a..b, ((P + Q).eval t)^2) ≤
      2 * (∫ t in a..b, (P.eval t)^2) +
      2 * (∫ t in a..b, (Q.eval t)^2) := by
  have hP : IntervalIntegrable (fun t => (P.eval t)^2) volume a b :=
    (P.continuous.pow 2).intervalIntegrable a b
  have hQ : IntervalIntegrable (fun t => (Q.eval t)^2) volume a b :=
    (Q.continuous.pow 2).intervalIntegrable a b
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => ((P + Q).eval t)^2)
    (g := fun t => 2 * ((P.eval t)^2 + (Q.eval t)^2)) hab
    ((P + Q).continuous.pow 2 |>.intervalIntegrable a b)
    ((hP.add hQ).const_mul 2)
    (fun t _ => by rw [Polynomial.eval_add]; exact add_sq_le)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hP hQ,
    mul_add] at h
  exact h

/-- The true modal graph energy on a physical slab is nonnegative. -/
theorem heatSpectralPolynomial_energy_nonneg_internal
    {a b eig : ℝ} (hab : a ≤ b) (heig : 0 < eig) (P : ℝ[X]) :
    0 ≤ eig * (∫ t in a..b, (P.eval t)^2) +
      eig⁻¹ * (∫ t in a..b, (P.derivative.eval t)^2) := by
  apply add_nonneg
  · exact mul_nonneg heig.le (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))
  · exact mul_nonneg (inv_pos.mpr heig).le
      (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))

/-- Adding two polynomial corrections costs at most twice their two actual
modal graph energies, uniformly in the mode, interval and degrees. -/
theorem heatSpectralPolynomial_energy_add_le_internal
    {a b eig : ℝ} (hab : a ≤ b) (heig : 0 < eig) (P Q : ℝ[X]) :
    eig * (∫ t in a..b, ((P + Q).eval t)^2) +
        eig⁻¹ * (∫ t in a..b, ((P + Q).derivative.eval t)^2) ≤
      2 * (eig * (∫ t in a..b, (P.eval t)^2) +
        eig⁻¹ * (∫ t in a..b, (P.derivative.eval t)^2)) +
      2 * (eig * (∫ t in a..b, (Q.eval t)^2) +
        eig⁻¹ * (∫ t in a..b, (Q.derivative.eval t)^2)) := by
  rw [Polynomial.derivative_add]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (integral_square_add_le a b hab P Q) heig.le)
    (mul_le_mul_of_nonneg_left
      (integral_square_add_le a b hab P.derivative Q.derivative)
      (inv_pos.mpr heig).le)).trans_eq (by ring)

end SpaceTimeOptimality.Optimality
