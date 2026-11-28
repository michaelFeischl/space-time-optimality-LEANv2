module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace SpaceTimeOptimality.Optimality

/-- Uniform constants for the instance-optimality proof (source lines 140 and
157): given `A, D, Λ ≥ 1`, some `K ≥ 1` satisfies
`A (2/K² + 1/K) ≤ 1/(4D²)` and `D/K ≤ 1/2`, and some `C` exceeds both
`max {6ΛK, K, 1}` and `3Λ`. -/
theorem exists_budget_constants_internal
    (A D Λ : ℝ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hΛ : 1 ≤ Λ) :
    ∃ K C : ℝ, 1 ≤ K ∧
      A * (2 / K ^ 2 + 1 / K) ≤ 1 / (4 * D ^ 2) ∧
      D / K ≤ 1 / 2 ∧
      max (6 * Λ * K) (max K 1) < C ∧ 3 * Λ < C := by
  have hDsq : 1 ≤ D ^ 2 := by nlinarith
  have hAD : 1 ≤ A * D ^ 2 := by nlinarith
  set K : ℝ := 16 * A * D ^ 2 with hKdef
  have hK : 1 ≤ K := by nlinarith
  have hKpos : 0 < K := by linarith
  have hApos : 0 < A := by linarith
  have hDpos : 0 < D := by linarith
  have hsq : 2 / K ^ 2 ≤ 2 / K :=
    div_le_div_of_nonneg_left (by norm_num) hKpos (by nlinarith)
  have hthree : A * (2 / K ^ 2 + 1 / K) ≤ 3 * A / K := by
    have hsum : 2 / K ^ 2 + 1 / K ≤ 3 / K := by
      have : 2 / K + 1 / K = 3 / K := by ring
      linarith
    calc A * (2 / K ^ 2 + 1 / K) ≤ A * (3 / K) :=
          mul_le_mul_of_nonneg_left hsum hApos.le
      _ = 3 * A / K := by ring
  have hval : 3 * A / K = 3 / (16 * D ^ 2) := by
    rw [hKdef]
    field_simp
  have hquarter : 3 / (16 * D ^ 2) ≤ 1 / (4 * D ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hDK : D / K ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    nlinarith
  refine ⟨K, max (6 * Λ * K) (max K 1) + 1, hK, ?_, hDK, by linarith, ?_⟩
  · calc A * (2 / K ^ 2 + 1 / K) ≤ 3 * A / K := hthree
      _ = 3 / (16 * D ^ 2) := hval
      _ ≤ 1 / (4 * D ^ 2) := hquarter
  · have h6 : 3 * Λ < 6 * Λ * K := by nlinarith
    have hmax : 6 * Λ * K ≤ max (6 * Λ * K) (max K 1) := le_max_left _ _
    linarith

/-- Scalar step of source lines 155–161: if a size `u` satisfies
`u ≤ 3ΛB` and `C q ≤ u` with `C > max {6ΛK, K, 1}`, then `q ≤ (B/2)/K`.
This is an exact real implication, not an execution property. -/
theorem le_half_budget_div_of_mul_le_size_internal
    (Λ K C B q u : ℝ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hC : max (6 * Λ * K) (max K 1) < C) (hq : 0 ≤ q)
    (hsize : u ≤ 3 * Λ * B) (hcmp : C * q ≤ u) :
    q ≤ (B / 2) / K := by
  have hKpos : 0 < K := by linarith
  have h6C : 6 * Λ * K < C := lt_of_le_of_lt (le_max_left _ _) hC
  have hmul : 6 * Λ * K * q ≤ C * q := mul_le_mul_of_nonneg_right h6C.le hq
  have hchain : Λ * (2 * K * q) ≤ Λ * B := by nlinarith
  have hΛpos : 0 < Λ := by linarith
  have hKq : 2 * K * q ≤ B := le_of_mul_le_mul_left hchain hΛpos
  rw [le_div_iff₀ hKpos]
  linarith

/-- Scalar step of source lines 157–159: if `C > 3Λ`, `n₀ > 0` and
`u ≤ 3Λ n₀`, then no `q ≥ n₀` satisfies `C q ≤ u`.
This is an exact real implication, not an execution property. -/
theorem not_mul_le_size_of_ge_internal
    (Λ C n₀ u : ℝ) (hΛ : 1 ≤ Λ) (hn₀ : 0 < n₀) (hC : 3 * Λ < C)
    (hsize : u ≤ 3 * Λ * n₀) :
    ∀ q : ℝ, n₀ ≤ q → ¬ C * q ≤ u := by
  intro q hq hcmp
  have hqpos : 0 < q := lt_of_lt_of_le hn₀ hq
  have hstrict : 3 * Λ * q < C * q := mul_lt_mul_of_pos_right hC hqpos
  have hmono : 3 * Λ * n₀ ≤ 3 * Λ * q :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

end SpaceTimeOptimality.Optimality
