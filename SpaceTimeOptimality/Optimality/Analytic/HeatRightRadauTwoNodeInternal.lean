module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauRuleInternal

/-!
# The constructive two-node right-Radau rule
-/

@[expose] public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem heatRadauTwo_quadratic_integral (a b c₀ c₁ c₂ : ℝ) :
    (∫ t in a..b, c₀ + c₁ * t + c₂ * t ^ 2) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) +
        c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  have h₀ : IntervalIntegrable (fun _ : ℝ => c₀) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have h₁ : IntervalIntegrable (fun t : ℝ => c₁ * t) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have h₂ : IntervalIntegrable (fun t : ℝ => c₂ * t ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add (h₀.add h₁) h₂,
    intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hlin : (∫ t in a..b, t) = (b ^ 2 - a ^ 2) / 2 := by
    convert (integral_pow (a := a) (b := b) (n := 1)) using 1 <;> norm_num
  simp only [intervalIntegral.integral_const, integral_pow,
    smul_eq_mul]
  rw [hlin]
  ring

private theorem heatRadauTwo_quadratic_exact (a b c₀ c₁ c₂ : ℝ) :
    (∫ t in a..b, c₀ + c₁ * t + c₂ * t ^ 2) =
      (3 * (b - a) / 4) * (c₀ + c₁ * (a + (b - a) / 3) +
        c₂ * (a + (b - a) / 3) ^ 2) +
      ((b - a) / 4) * (c₀ + c₁ * b + c₂ * b ^ 2) := by
  rw [heatRadauTwo_quadratic_integral]
  ring

private theorem heatRadauTwo_polynomial_exact (a b : ℝ) (q : ℝ[X])
    (hq : q.natDegree ≤ 2) :
    (∫ t in a..b, q.eval t) =
      (3 * (b - a) / 4) * q.eval (a + (b - a) / 3) +
      ((b - a) / 4) * q.eval b := by
  have heval (t : ℝ) : q.eval t =
      q.coeff 0 + q.coeff 1 * t + q.coeff 2 * t ^ 2 := by
    rw [Polynomial.eval_eq_sum_range' (by omega : q.natDegree < 3)]
    simp [Finset.sum_range_succ]
  simp_rw [heval]
  exact heatRadauTwo_quadratic_exact a b (q.coeff 0) (q.coeff 1) (q.coeff 2)

/-- The right-Radau rule with nodes `a+(b-a)/3,b` and weights
`3(b-a)/4,(b-a)/4`, exact through degree two. -/
noncomputable def heatRightRadauTwoNode_internal (a b : ℝ) (hab : a < b) :
    HeatRightRadauRuleInternal 2 (by omega) a b hab where
  node i := if i.val = 0 then a + (b - a) / 3 else b
  weight i := if i.val = 0 then 3 * (b - a) / 4 else (b - a) / 4
  strictMono_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  first_gt_left := by
    simp
    linarith
  last_eq_right := by simp
  weight_pos := by
    intro i
    fin_cases i <;> simp_all <;> linarith
  quadrature_exact := by
    intro q hq
    simp [Fin.sum_univ_two, heatRadauTwo_polynomial_exact a b q hq]
  last_weight := by norm_num

end SpaceTimeOptimality.Optimality
