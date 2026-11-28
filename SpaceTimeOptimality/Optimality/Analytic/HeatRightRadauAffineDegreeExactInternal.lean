module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineIntegralInternal
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Affine transport of scalar polynomial quadrature exactness

The degree bound is unchanged when the unit rule is transported to a positive
physical time slab. This lemma does not assert a higher-degree unit rule.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_affine_degree_exact_internal
    {k N : ℕ} (a b : ℝ) (hab : a < b)
    (r ω : Fin k → ℝ)
    (hunit : ∀ q : ℝ[X], q.natDegree ≤ N →
      (∫ x : ℝ, q.eval x ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin k, ω i * q.eval (r i)) :
    ∀ q : ℝ[X], q.natDegree ≤ N →
      (∫ t in a..b, q.eval t) =
        ∑ i : Fin k, ((b - a) * ω i) * q.eval (a + (b - a) * r i) := by
  intro q hqDegree
  let d := b - a
  let L : ℝ[X] := C d * X + C a
  have hdNe : d ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hLDegree : L.natDegree = 1 := by
    exact natDegree_linear hdNe
  have hCompDegree : (q.comp L).natDegree = q.natDegree := by
    rw [Polynomial.natDegree_comp, hLDegree]
    simp
  have hEval (x : ℝ) : (q.comp L).eval x = q.eval (a + d * x) := by
    simp only [eval_comp]
    simp [L]
    ring
  have hunit' := hunit (q.comp L) (hCompDegree.trans_le hqDegree)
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
