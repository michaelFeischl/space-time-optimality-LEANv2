module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price threshold and the estimator bound on a realizing mesh in Theorem 3.1. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A single threshold depending on the comparison and realization constants
works at every price and every accuracy target. -/
theorem exists_price_threshold (A D : ℝ) (hA : 0 ≤ A) (hD : 0 < D) :
    ∃ K : ℝ, 1 < K ∧ A * (2 / K ^ 2 + 1 / K) ≤ 1 / (4 * D ^ 2) ∧
      D / K ≤ 1 / 2 := by
  let K := max (12 * A * D ^ 2) (2 * D) + 2
  have hlarge : 12 * A * D ^ 2 ≤ K := by
    dsimp [K]
    linarith only [le_max_left (12 * A * D ^ 2) (2 * D)]
  have hdom : 2 * D < K := by
    dsimp [K]
    linarith only [le_max_right (12 * A * D ^ 2) (2 * D)]
  have h1 : 1 < K := by
    dsimp [K]
    linarith only [le_max_right (12 * A * D ^ 2) (2 * D), hD]
  have hK : 0 < K := zero_lt_one.trans h1
  have hsq : K ≤ K ^ 2 := by nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr h1.le)]
  refine ⟨K, h1, ?_, (div_le_div_iff₀ hK (by norm_num : (0:ℝ)<2)).mpr (by linarith)⟩
  calc
    A * (2 / K ^ 2 + 1 / K) ≤ A * (2 / K + 1 / K) := by
      gcongr
    _ = 3 * A / K := by ring
    _ ≤ 1 / (4 * D ^ 2) := (div_le_div_iff₀ hK (by positivity)).mpr (by linarith)

/-- Compare both estimators and the competitor count at one budget. Any
realization whose score is no larger than the comparison score meets the
measured acceptance target. -/
theorem price_realization_le_target
    {A D K B τ n ηQ ηF Φ ηU : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hK : 0 < K) (hB : 0 < B)
    (hτ : 0 ≤ τ) (hQ : 0 ≤ ηQ) (hF : 0 ≤ ηF)
    (hscale : A * (2 / K ^ 2 + 1 / K) ≤ 1 / (4 * D ^ 2))
    (hscale' : D / K ≤ 1 / 2)
    (hq : ηQ ≤ τ / K) (hf : ηF ≤ τ / K) (hn : n ≤ B / K)
    (hscore : Φ ≤ A * (ηQ ^ 2 + ηF ^ 2 + (τ ^ 2 / B) * n))
    (hreal : ηU ≤ D * (Real.sqrt Φ + ηF)) : ηU ≤ τ := by
  have hcost : τ ^ 2 / B * n ≤ τ ^ 2 / K := calc
    _ ≤ τ ^ 2 / B * (B / K) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by field_simp
  have hs : Φ ≤ (τ / (2 * D)) ^ 2 := calc
    Φ ≤ A * (ηQ ^ 2 + ηF ^ 2 + (τ ^ 2 / B) * n) := hscore
    _ ≤ A * ((τ / K) ^ 2 + (τ / K) ^ 2 + τ ^ 2 / K) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (pow_le_pow_left₀ hQ hq 2) (pow_le_pow_left₀ hF hf 2)) hcost) hA
    _ = τ ^ 2 * (A * (2 / K ^ 2 + 1 / K)) := by ring
    _ ≤ τ ^ 2 * (1 / (4 * D ^ 2)) := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
    _ = _ := by field_simp; ring
  have hroot := (Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩)
  calc
    ηU ≤ D * (Real.sqrt Φ + ηF) := hreal
    _ ≤ D * (τ / (2 * D) + τ / K) :=
      mul_le_mul_of_nonneg_left (add_le_add hroot hf) hD.le
    _ = τ / 2 + τ * (D / K) := by field_simp
    _ ≤ τ / 2 + τ * (1 / 2) := by gcongr
    _ = τ := by ring

end SpaceTimeOptimality.Optimality
