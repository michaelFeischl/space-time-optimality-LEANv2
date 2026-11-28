module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialEnergyFTCInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialInnerQuadratureInternal
import Mathlib.Tactic.Linarith

/-! The positive correction in the local Radau energy formula,
the Radau companion paper, for a scalar quadrature rule on the physical slab. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- On a positive slab the derivative paired with the right-Radau interpolant
equals the endpoint energy change plus half the squared incoming defect. -/
theorem HeatRightRadauRuleInternal.integral_derivative_inner_interpolant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab) (P S : PolynomialModule ℝ H)
    (hP : ∀ m, k < m → P.coeff m = 0) (hS : ∀ m, k - 1 < m → S.coeff m = 0)
    (hnodes : ∀ i, PolynomialModule.eval (R.node i) P = PolynomialModule.eval (R.node i) S) :
    (∫ t in a..b, inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))
      (PolynomialModule.eval t S)) =
      (‖PolynomialModule.eval b P‖ ^ 2 - ‖PolynomialModule.eval a P‖ ^ 2 +
        ‖PolynomialModule.eval a P - PolynomialModule.eval a S‖ ^ 2) / 2 := by
  let E := P - S
  let v := fun (q : PolynomialModule ℝ H) (t : ℝ) => PolynomialModule.eval t q
  let d := fun q : PolynomialModule ℝ H => heatPolynomialModuleDerivativeInternal q
  have hc (q : PolynomialModule ℝ H) : Continuous (v q) :=
    continuous_iff_continuousAt.mpr fun t => (heatPolynomialModule_hasDerivAt_eval_internal q t).continuousAt
  have hE (t : ℝ) : v E t = v P t - v S t := map_sub _ _ _
  have hdE (t : ℝ) : v (d E) t = v (d P) t - v (d S) t := by
    apply (heatPolynomialModule_hasDerivAt_eval_internal E t).unique
    change HasDerivAt (v E) _ t
    rw [show v E = fun x => v P x - v S x from funext hE]
    exact (heatPolynomialModule_hasDerivAt_eval_internal P t).sub
      (heatPolynomialModule_hasDerivAt_eval_internal S t)
  have hdegE (m : ℕ) (hm : k < m) : E.coeff m = 0 := by
    change P.coeff m - S.coeff m = 0
    rw [hP m hm, hS m (by omega), sub_zero]
  have hdegDS (m : ℕ) (hm : k - 2 < m) : (d S).coeff m = 0 :=
    heatPolynomialModuleDerivative_coeff_eq_zero S (k - 2) (fun i hi => hS i (by omega)) m hm
  have horth : (∫ t in a..b, inner ℝ (v (d S) t) (v E t)) = 0 := by
    rw [R.integral_inner_eval (d S) E (k - 2) k hdegDS hdegE (by omega)]
    apply Finset.sum_eq_zero
    intro i _
    change R.weight i * inner ℝ (v (d S) (R.node i)) (v E (R.node i)) = 0
    simp only [hE, show v P (R.node i) = v S (R.node i) from hnodes i,
      sub_self, inner_zero_right, mul_zero]
  have hlast : v E b = 0 := by
    rw [hE, ← R.last_eq_right, show v P _ = v S _ from hnodes _, sub_self]
  have heP := heatPolynomial_energy_integral P a b
  have heE := heatPolynomial_energy_integral E a b
  change (∫ t in a..b, inner ℝ (v (d E) t) (v E t)) = (‖v E b‖ ^ 2 - ‖v E a‖ ^ 2) / 2 at heE
  rw [hlast, hE a, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub] at heE
  change (∫ t in a..b, inner ℝ (v (d P) t) (v P t)) = (‖v P b‖ ^ 2 - ‖v P a‖ ^ 2) / 2 at heP
  have split : (∫ t in a..b, inner ℝ (v (d E) t) (v E t)) =
      ((∫ t in a..b, inner ℝ (v (d P) t) (v P t)) -
        (∫ t in a..b, inner ℝ (v (d P) t) (v S t))) -
          (∫ t in a..b, inner ℝ (v (d S) t) (v E t)) := by
    rw [← intervalIntegral.integral_sub (((hc (d P)).inner (hc P)).intervalIntegrable a b)
      (((hc (d P)).inner (hc S)).intervalIntegrable a b)]
    rw [← intervalIntegral.integral_sub ((((hc (d P)).inner (hc P)).sub
      ((hc (d P)).inner (hc S))).intervalIntegrable a b)
      (((hc (d S)).inner (hc E)).intervalIntegrable a b)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hdE, inner_sub_left, ← inner_sub_right, ← hE]
  change (∫ t in a..b, inner ℝ (v (d P) t) (v S t)) =
    (‖v P b‖ ^ 2 - ‖v P a‖ ^ 2 + ‖v P a - v S a‖ ^ 2) / 2
  linarith

end SpaceTimeOptimality.Optimality
