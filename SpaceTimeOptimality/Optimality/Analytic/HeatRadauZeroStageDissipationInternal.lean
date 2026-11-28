module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialRadauEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal
import Mathlib.Tactic.Linarith

/-! A fixed-slab consequence of the homogeneous collocation equations and
the Radau energy identity, the Radau companion paper. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- If a trial enters a slab with zero trace and its nodal energy equations
balance the derivative pairing against nonnegative dissipation, each stage
has zero dissipation. -/
theorem HeatRightRadauRuleInternal.dissipation_eq_zero_of_zero_incoming
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab) (P : PolynomialModule ℝ H)
    (hdeg : ∀ m, k < m → P.coeff m = 0) (hleft : PolynomialModule.eval a P = 0)
    (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hstage : ∀ i, inner ℝ
      (PolynomialModule.eval (R.node i) (heatPolynomialModuleDerivativeInternal P))
      (PolynomialModule.eval (R.node i) P) + c i = 0) : ∀ i, c i = 0 := by
  obtain ⟨S, hmatch, _⟩ := heatPolynomialModule_fin_nodes_existsUnique_internal
    R.node R.strictMono_node.injective (fun i => PolynomialModule.eval (R.node i) P)
  have hS (m : ℕ) (hm : k - 1 < m) := S.property m (by omega : k ≤ m)
  have hdP (m : ℕ) (hm : k - 1 < m) :=
    heatPolynomialModuleDerivative_coeff_eq_zero P (k - 1)
      (fun l hl => hdeg l (by omega)) m hm
  have henergy := R.integral_derivative_inner_interpolant P S.val hdeg hS
    (fun i => (hmatch i).symm)
  rw [R.integral_inner_eval _ S.val (k - 1) (k - 1) hdP hS (by omega),
    hleft, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at henergy
  have hsum : (∑ i, R.weight i * inner ℝ
      (PolynomialModule.eval (R.node i) (heatPolynomialModuleDerivativeInternal P))
      (PolynomialModule.eval (R.node i) S.val)) = -∑ i, R.weight i * c i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmatch i, eq_neg_of_add_eq_zero_left (hstage i), mul_neg]
  rw [hsum] at henergy
  intro i
  have hi := Finset.single_le_sum (f := fun l => R.weight l * c l)
    (fun l _ => mul_nonneg (R.weight_pos l).le (hc l)) (Finset.mem_univ i)
  have hprod : R.weight i * c i ≤ 0 := by
    linarith [sq_nonneg ‖PolynomialModule.eval b P‖, sq_nonneg ‖(0 : H) - PolynomialModule.eval a S.val‖]
  exact le_antisymm (nonpos_of_mul_nonpos_right hprod (R.weight_pos i)) (hc i)

end SpaceTimeOptimality.Optimality
