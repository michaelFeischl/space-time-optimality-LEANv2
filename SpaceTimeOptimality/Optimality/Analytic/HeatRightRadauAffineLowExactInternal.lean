module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineIntegralInternal
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Affine transport of a low-degree scalar quadrature rule

Nodes move by `a+(b-a)x` and weights scale by `b-a`. This proof uses the
actual polynomial change of variable and preserves the degree bound.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_affine_low_exact_internal
    {k : ℕ} (a b : ℝ) (hab : a < b)
    (r ω : Fin k → ℝ)
    (hunit : ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
      (∫ x : ℝ, q.eval x ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin k, ω i * q.eval (r i)) :
    ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
      (∫ t in a..b, q.eval t) =
        ∑ i : Fin k, ((b - a) * ω i) * q.eval (a + (b - a) * r i) := by
  intro q hqDegree
  let d := b - a
  let L : ℝ[X] := C d * X + C a
  have hdNe : d ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hLDegree : L.degree = 1 := degree_linear hdNe
  have hCompDegree : (q.comp L).degree = q.degree := by
    rw [Polynomial.degree_comp (by rw [hLDegree]; simp), hLDegree]
    simp
  have hEval (x : ℝ) : (q.comp L).eval x = q.eval (a + d * x) := by
    simp only [eval_comp]
    simp [L]
    ring
  have hunit' := hunit (q.comp L) (hCompDegree.trans_lt hqDegree)
  have hunitInt : (∫ x in (0 : ℝ)..1, q.eval (a + d * x)) =
      ∑ i : Fin k, ω i * q.eval (a + d * r i) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    simpa only [← hEval] using hunit'
  calc
    (∫ t in a..b, q.eval t) =
        d * (∫ x in (0 : ℝ)..1, q.eval (a + d * x)) := by
          simpa only [d] using heatRightRadau_affine_integral_internal a b hab q
    _ = d * ∑ i : Fin k, ω i * q.eval (a + d * r i) := by rw [hunitInt]
    _ = ∑ i : Fin k, (d * ω i) * q.eval (a + d * r i) := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]

end SpaceTimeOptimality.Optimality
