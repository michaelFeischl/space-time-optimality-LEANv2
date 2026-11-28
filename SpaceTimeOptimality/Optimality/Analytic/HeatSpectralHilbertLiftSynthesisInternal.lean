module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralScalarLiftFamilyInternal

/-! Polynomial synthesis and exact derivative coordinates for a common basis. -/
public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

/-- A scalar coordinate identity of polynomials also identifies their actual
classical derivatives. -/
theorem heatSpectral_polynomialCoordinate_derivative_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (P : PolynomialModule ℝ E) (p : ℝ[X])
    (h : ∀ t, p.eval t = L (PolynomialModule.eval t P)) (t : ℝ) :
    p.derivative.eval t = L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) := by
  have h1 := p.hasDerivAt t
  have he : (fun s => p.eval s) = (fun s => L (PolynomialModule.eval s P)) := funext h
  rw [he] at h1
  exact h1.unique (L.hasFDerivAt.comp_hasDerivAt t
    (heatPolynomialModule_hasDerivAt_eval_internal P t))

/-- The explicit finite polynomial sum has the prescribed scalar coordinates
and coefficient degree, including an empty index set. -/
theorem heatSpectral_polynomialSynthesis_internal
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (φ : ι → E) (c : ι → E →L[ℝ] ℝ)
    (hcoord : ∀ a : ι → ℝ, ∀ m, c m (∑ j, a j • φ j) = a m)
    (w : ι → ℝ[X]) (k : ℕ) (hw : ∀ m, (w m).natDegree ≤ k) :
    let W := ∑ m, (w m) • PolynomialModule.single ℝ 0 (φ m)
    (∀ n, k < n → W.coeff n = 0) ∧
    (∀ t, PolynomialModule.eval t W = ∑ m, (w m).eval t • φ m) ∧
    (∀ m t, c m (PolynomialModule.eval t W) = (w m).eval t) := by
  classical
  intro W
  have he (t : ℝ) : PolynomialModule.eval t W = ∑ m, (w m).eval t • φ m := by
    simp only [W,map_sum,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul]
  refine ⟨?_,he,?_⟩
  · intro n hn
    change (∑ m, (w m) • PolynomialModule.single ℝ 0 (φ m)).coeff n = 0
    simp only [PolynomialModule.coeff_sum, Finset.sum_apply',
      PolynomialModule.smul_single_apply, Nat.zero_le, ite_true, Nat.sub_zero]
    apply Finset.sum_eq_zero
    intro m _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hw m).trans_lt hn),zero_smul]
  · intro m t
    rw [he]
    exact hcoord (fun j => (w j).eval t) m

end SpaceTimeOptimality.Optimality
