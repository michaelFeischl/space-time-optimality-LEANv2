module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Ambient integration by parts for two smooth functions supported in `Ω`. -/
theorem spatialTestFunction_integral_mul_fderiv
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    (∫ x, (φ : TestFunction Ω ℝ ⊤) x *
      fderiv ℝ (ψ : TestFunction Ω ℝ ⊤) x v ∂volume) =
      -(∫ x, fderiv ℝ (φ : TestFunction Ω ℝ ⊤) x v *
        (ψ : TestFunction Ω ℝ ⊤) x ∂volume) := by
  let φ' : TestFunction Ω ℝ ⊤ := φ
  let ψ' : TestFunction Ω ℝ ⊤ := ψ
  have hdφ : Continuous (fun x => fderiv ℝ (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) :=
    (φ'.contDiff.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hdψ : Continuous (fun x => fderiv ℝ (ψ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) :=
    (ψ'.contDiff.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hderivφψ : Integrable
      (fun x => fderiv ℝ (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x v * ψ' x)
      volume :=
    (hdφ.mul ψ'.continuous).integrable_of_hasCompactSupport
      ψ'.hasCompactSupport.mul_left
  have hφderivψ : Integrable
      (fun x => φ' x * fderiv ℝ (ψ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x v)
      volume :=
    (φ'.continuous.mul hdψ).integrable_of_hasCompactSupport
      φ'.hasCompactSupport.mul_right
  have hφψ : Integrable (fun x => φ' x * ψ' x) volume :=
    (φ'.continuous.mul ψ'.continuous).integrable_of_hasCompactSupport
      φ'.hasCompactSupport.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hderivφψ hφderivψ hφψ
    (fun x _ => φ'.contDiff.differentiable (by simp) x)
    (fun x _ => ψ'.contDiff.differentiable (by simp) x)

end SpaceTimeOptimality.Optimality.Provider
