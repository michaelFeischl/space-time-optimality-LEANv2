module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauRuleInternal
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Quadrature for the scalar product of two Hilbert-valued time polynomials
in the Radau companion paper. -/

public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The pointwise real inner product of two vector polynomials is a scalar
polynomial whose degree is at most the sum of their degree bounds. -/
theorem heatPolynomial_inner_exists_scalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P Q : PolynomialModule ℝ H) (m n : ℕ)
    (hP : ∀ i, m < i → P.coeff i = 0) (hQ : ∀ j, n < j → Q.coeff j = 0) :
    ∃ s : ℝ[X], s.natDegree ≤ m + n ∧ ∀ t : ℝ, s.eval t =
      inner ℝ (PolynomialModule.eval t P) (PolynomialModule.eval t Q) := by
  classical
  let s : ℝ[X] := ∑ i ∈ P.coeff.support, ∑ j ∈ Q.coeff.support,
    monomial (i + j) (inner ℝ (P.coeff i) (Q.coeff j))
  refine ⟨s, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    apply (Polynomial.natDegree_monomial_le _).trans
    exact Nat.add_le_add (le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hi) (hP i h))
      (le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hj) (hQ j h))
  · intro t
    change s.eval t = inner ℝ (∑ i ∈ P.coeff.support, t ^ i • P.coeff i)
      (∑ j ∈ Q.coeff.support, t ^ j • Q.coeff j)
    simp only [s, Polynomial.eval_finsetSum, Polynomial.eval_monomial, pow_add, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- Apply the physical rule to vector polynomial pairings in the exactness
range, including projected loads and derivative tests. -/
theorem HeatRightRadauRuleInternal.integral_inner_eval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab) (P Q : PolynomialModule ℝ H) (m n : ℕ)
    (hP : ∀ i, m < i → P.coeff i = 0) (hQ : ∀ j, n < j → Q.coeff j = 0)
    (hmn : m + n ≤ 2 * k - 2) :
    (∫ t in a..b, inner ℝ (PolynomialModule.eval t P) (PolynomialModule.eval t Q)) =
      ∑ i, R.weight i * inner ℝ (PolynomialModule.eval (R.node i) P)
        (PolynomialModule.eval (R.node i) Q) := by
  obtain ⟨s, hs, heval⟩ := heatPolynomial_inner_exists_scalar P Q m n hP hQ
  simpa only [heval] using R.quadrature_exact s (hs.trans hmn)

end SpaceTimeOptimality.Optimality
