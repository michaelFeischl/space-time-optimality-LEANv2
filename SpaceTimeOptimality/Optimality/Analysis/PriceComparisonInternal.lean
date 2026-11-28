module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.CompleteLattice.Basic

public section

open scoped NNReal ENNReal

namespace SpaceTimeOptimality.Optimality

/-- The scalar step that converts the first failed half-budget into the
cardinality threshold for every competitor in the final comparison class. -/
theorem priceComparison_competitor_halfBudget_internal
    {Mesh : Type*} (count : Mesh → ℕ) (U Q : Mesh)
    (Λ K C B : ℝ≥0) (hΛ : 0 < Λ)
    (hCscale : 6 * Λ * K ≤ C)
    (hsize : (count U : ℝ≥0) ≤ 3 * Λ * B)
    (hQ : C * (count Q : ℝ≥0) ≤ (count U : ℝ≥0)) :
    2 * K * (count Q : ℝ≥0) ≤ B := by
  have hscaled : (3 * Λ) * (2 * K * (count Q : ℝ≥0)) ≤ (3 * Λ) * B := by
    calc
      _ = (6 * Λ * K) * (count Q : ℝ≥0) := by ring
      _ ≤ C * (count Q : ℝ≥0) :=
        mul_le_mul_of_nonneg_right hCscale (by positivity)
      _ ≤ (count U : ℝ≥0) := hQ
      _ ≤ 3 * Λ * B := hsize
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ≥0) < 3 * Λ)).mp hscaled

/-- The final positive-level price comparison. The failure hypothesis refers
only to the actual last failed half-budget; it is not a root theorem premise. -/
theorem priceComparison_le_inf_internal
    {Mesh : Type*} (admissible : Mesh → Prop) (count : Mesh → ℕ)
    (η : Mesh → ℝ≥0) (U : Mesh) (Λ K C B τ : ℝ≥0)
    (hΛ : 0 < Λ) (hK : 0 < K) (hC : 0 < C)
    (hCscale : 6 * Λ * K ≤ C) (hKC : K ≤ C)
    (hsize : (count U : ℝ≥0) ≤ 3 * Λ * B)
    (haccept : η U ≤ τ)
    (hfailed : ∀ Q, admissible Q →
      2 * K * (count Q : ℝ≥0) ≤ B → τ / K < η Q) :
    (η U : ℝ≥0∞) ≤ (C : ℝ≥0∞) *
      ⨅ Q : {Q : Mesh // admissible Q ∧
        C * (count Q : ℝ≥0) ≤ (count U : ℝ≥0)},
        (η Q.1 : ℝ≥0∞) := by
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast ne_of_gt hC) (by simp)]
  refine le_iInf fun Q => ?_
  have hbudget : 2 * K * (count Q.1 : ℝ≥0) ≤ B :=
    priceComparison_competitor_halfBudget_internal count U Q.1 Λ K C B
      hΛ hCscale hsize Q.2.2
  have hq : τ / K < η Q.1 := hfailed Q.1 Q.2.1 hbudget
  have hτ : τ < K * η Q.1 := by
    simpa only [mul_comm] using (div_lt_iff₀ hK).mp hq
  have hpoint : η U ≤ C * η Q.1 :=
    le_of_lt ((haccept.trans_lt hτ).trans_le
      (mul_le_mul_of_nonneg_right hKC (by positivity)))
  exact ENNReal.coe_le_coe.mpr hpoint

/-- A first-budget or initial-level comparison class is empty once its
minimum possible prism count exceeds the allowed comparison count. -/
theorem priceComparison_empty_of_minCount_internal
    {Mesh : Type*} (admissible : Mesh → Prop) (count : Mesh → ℕ)
    (η : Mesh → ℝ≥0) (U : Mesh) (C minCount : ℝ≥0)
    (hmin : ∀ Q, admissible Q → minCount ≤ (count Q : ℝ≥0))
    (hsmall : (count U : ℝ≥0) < C * minCount) :
    (⨅ Q : {Q : Mesh // admissible Q ∧
      C * (count Q : ℝ≥0) ≤ (count U : ℝ≥0)},
      (η Q.1 : ℝ≥0∞)) = ⊤ := by
  letI : IsEmpty {Q : Mesh // admissible Q ∧
      C * (count Q : ℝ≥0) ≤ (count U : ℝ≥0)} :=
    ⟨fun Q => (not_le_of_gt hsmall)
      ((mul_le_mul_of_nonneg_left (hmin Q.1 Q.2.1) (by positivity)).trans Q.2.2)⟩
  simp

/-- A zero estimator satisfies the extended-infimum comparison, even when
the competitor class is empty. -/
theorem priceComparison_zero_internal
    {Mesh : Type*} (admissible : Mesh → Prop) (count : Mesh → ℕ)
    (η : Mesh → ℝ≥0) (U : Mesh) (C : ℝ≥0)
    (hzero : η U = 0) :
    (η U : ℝ≥0∞) ≤ (C : ℝ≥0∞) *
      ⨅ Q : {Q : Mesh // admissible Q ∧
        C * (count Q : ℝ≥0) ≤ (count U : ℝ≥0)},
        (η Q.1 : ℝ≥0∞) := by
  simp [hzero]

end SpaceTimeOptimality.Optimality
