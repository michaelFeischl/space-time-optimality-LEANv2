module
public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section
open Set MeasureTheory TopologicalSpace
open scoped Interval
namespace SpaceTimeOptimality.Optimality

theorem oneDimPolynomial_localTest_integral_mul_deriv
    (T : SpatialInterval) (q : Polynomial ℝ)
    (ψ : TestFunction (⟨Ioo T.left T.right, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ x in Ioo T.left T.right, q.eval x * deriv (ψ : ℝ → ℝ) x ∂volume) =
      - ∫ x in Ioo T.left T.right, q.derivative.eval x * ψ x ∂volume := by
  have hψderiv : Continuous (deriv (ψ : ℝ → ℝ)) :=
    ψ.contDiff.continuous_deriv (by simp)
  have hqderiv : Continuous (fun x : ℝ => q.derivative.eval x) :=
    q.derivative.differentiable.continuous
  have hψa : ψ T.left = 0 := by
    apply ψ.zero_on_compl
    simp
  have hψb : ψ T.right = 0 := by
    apply ψ.zero_on_compl
    simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := T.left) (b := T.right)
    (u := fun x : ℝ => q.eval x) (u' := fun x => q.derivative.eval x)
    (v := (ψ : ℝ → ℝ)) (v' := deriv (ψ : ℝ → ℝ))
    q.differentiable.continuous.continuousOn ψ.continuous.continuousOn
    (fun x _ => q.hasDerivAt x)
    (fun x _ => ψ.contDiff.differentiable (by simp) x |>.hasDerivAt)
    (hqderiv.intervalIntegrable T.left T.right)
    (hψderiv.intervalIntegrable T.left T.right)
  rw [intervalIntegral.integral_of_le T.left_lt_right.le,
    intervalIntegral.integral_of_le T.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  simpa [hψa, hψb] using hibp

end SpaceTimeOptimality.Optimality
