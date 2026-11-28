module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivative
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

public section

namespace SpaceTimeOptimality.Optimality

/-- Coefficientwise differentiation lowers a positive upper degree bound by one. -/
theorem heatPolynomialModuleDerivative_coeff_eq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (P : PolynomialModule ℝ H) (j : ℕ) (hP : ∀ m, j + 1 < m → P.coeff m = 0)
    (m : ℕ) (hm : j < m) : (heatPolynomialModuleDerivativeInternal P).coeff m = 0 := by
  classical
  simp only [heatPolynomialModuleDerivativeInternal, Finsupp.sum, PolynomialModule.coeff_sum,
    Finsupp.finsetSum_apply, PolynomialModule.coeff_single]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ j + 1 := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hi) (hP i h)
  apply Finsupp.single_eq_of_ne
  omega

/-- Evaluation of a vector polynomial has the expected derivative, without
any completeness assumption on its coefficient space. -/
theorem heatPolynomialModule_hasDerivAt_eval_internal
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : PolynomialModule ℝ Z) (t : ℝ) :
    HasDerivAt (fun s : ℝ => PolynomialModule.eval s P)
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) t := by
  have hsum : HasDerivAt
      (∑ m ∈ P.coeff.support, fun s : ℝ => s ^ m • P.coeff m)
      (∑ m ∈ P.coeff.support, ((m : ℝ) * t ^ (m - 1)) • P.coeff m) t := by
    apply HasDerivAt.sum
    intro m hm
    exact (hasDerivAt_pow m t).smul_const (P.coeff m)
  have hD : PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) =
      ∑ m ∈ P.coeff.support, ((m : ℝ) * t ^ (m - 1)) • P.coeff m := by
    unfold heatPolynomialModuleDerivativeInternal
    change PolynomialModule.eval t
      (∑ m ∈ P.coeff.support,
        PolynomialModule.single ℝ (m - 1) ((m : ℝ) • P.coeff m)) = _
    rw [map_sum]
    simp only [PolynomialModule.eval_single]
    congr 1
    ext m
    rw [smul_comm, mul_smul]
  rw [hD]
  convert hsum using 1
  · funext s
    change (∑ m ∈ P.coeff.support, s ^ m • P.coeff m) = _
    simp only [Finset.sum_apply]

end SpaceTimeOptimality.Optimality
