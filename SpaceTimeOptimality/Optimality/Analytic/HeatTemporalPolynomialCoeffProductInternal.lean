module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialOfCoeffs

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalInjectiveInternal

/-!
# Finite coefficient product for spatial L²-valued time polynomials

The product has finitely many factors, but each spatial L² factor may be
infinite-dimensional. This is the coefficient model needed for a Gram bound.
-/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatTemporalPolynomial_ofCoeffs_coeff
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (c : Fin (j + 1) → E) (k : ℕ) :
    (heatTemporalPolynomial_ofCoeffs j c).coeff k =
      if h : k < j + 1 then c ⟨k, h⟩ else 0 := by
  simp [heatTemporalPolynomial_ofCoeffs]

/-- Evaluation of the finite coefficient model is the expected finite
monomial sum. This is the exact form for the later scalar Gram estimate. -/
theorem heatTemporalPolynomial_ofCoeffs_eval
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (c : Fin (j + 1) → E) (t : ℝ) :
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c) =
      ∑ i : Fin (j + 1), t ^ i.val • c i := by
  classical
  change (heatTemporalPolynomial_ofCoeffs j c).coeff.sum
    (fun i m => t ^ i • m) = _
  unfold heatTemporalPolynomial_ofCoeffs
  rw [Finsupp.onFinset_sum]
  · rw [← Fin.sum_univ_eq_sum_range
        (fun a : ℕ => t ^ a • if h : a < j + 1 then c ⟨a, h⟩ else 0) (j + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp [i.isLt]
  · intro k
    simp

/-- Every finite coefficient product determines exactly one degree-`≤j`
spatial `L²`-valued temporal polynomial. -/
noncomputable def heatTemporalPolynomial_fromCoeffProduct_internal
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} (j : ℕ)
    (c : Fin (j + 1) → SpatialL2 n Ω) : HeatTemporalPolynomialLe n Ω j := by
  refine ⟨heatTemporalPolynomial_ofCoeffs j c, ?_⟩
  intro k hjk
  rw [heatTemporalPolynomial_ofCoeffs_coeff]
  have hnot : ¬ k < j + 1 := by omega
  simp [hnot]

/-- The bounded-degree polynomial carrier is equivalent to the finite
product of its spatial `L²` coefficients. This is a set equivalence; the
norm/Gram comparison needed for closed range is a separate theorem. -/
noncomputable def heatTemporalPolynomial_coeffProductEquiv_internal
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} (j : ℕ) :
    HeatTemporalPolynomialLe n Ω j ≃
      (Fin (j + 1) → SpatialL2 n Ω) where
  toFun p i := p.val.coeff i.val
  invFun := heatTemporalPolynomial_fromCoeffProduct_internal j
  left_inv := by
    intro p
    apply Subtype.ext
    apply PolynomialModule.ext
    ext k
    dsimp [heatTemporalPolynomial_fromCoeffProduct_internal]
    change (heatTemporalPolynomial_ofCoeffs j (fun i => p.val.coeff i.val)).coeff k =
      p.val.coeff k
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hk : k < j + 1
    · simp [hk]
    · have hjk : j < k := by omega
      simp [hk, p.property k hjk]
  right_inv := by
    intro c
    funext i
    dsimp [heatTemporalPolynomial_fromCoeffProduct_internal]
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    simp [i.isLt]

end SpaceTimeOptimality.Optimality
