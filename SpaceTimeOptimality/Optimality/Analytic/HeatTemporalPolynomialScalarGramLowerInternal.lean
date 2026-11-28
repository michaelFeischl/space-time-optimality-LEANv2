module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramInternal

/-! Positive scalar monomial Gram form has a uniform lower bound on each positive slab. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem heatTemporalScalarGram_continuous_internal
    (j : ℕ) (a b : ℝ) :
    Continuous (fun c : Fin (j + 1) → ℝ =>
      ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
        ∂(volume.restrict (Ioo a b))) := by
  have hcont : Continuous (fun p : (Fin (j + 1) → ℝ) × ℝ =>
      (∑ i : Fin (j + 1), p.2 ^ i.val * p.1 i) ^ 2) := by
    fun_prop
  have h := continuous_parametric_integral_of_continuous
    (f := fun c : Fin (j + 1) → ℝ => fun t : ℝ =>
      (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2)
    (μ := volume)
    (s := Icc a b) hcont isCompact_Icc
  simpa only [integral_Icc_eq_integral_Ioo] using h

theorem heatTemporalScalarGram_unit_lower_internal
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin (j + 1) → ℝ, ‖c‖ = 1 →
        δ ≤ ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
          ∂(volume.restrict (Ioo a b)) := by
  let Q : (Fin (j + 1) → ℝ) → ℝ := fun c =>
    ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
      ∂(volume.restrict (Ioo a b))
  have hcont : Continuous Q := by
    simpa only [Q] using heatTemporalScalarGram_continuous_internal j a b
  let S : Set (Fin (j + 1) → ℝ) := Metric.sphere 0 1
  have hcompact : IsCompact S := isCompact_sphere 0 1
  have hnonempty : S.Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨c₀, hc₀, hmin⟩ := hcompact.exists_isMinOn hnonempty hcont.continuousOn
  have hnorm₀ : ‖c₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hc₀
  have hcne : c₀ ≠ 0 := by
    intro hzero
    simp [hzero] at hnorm₀
  refine ⟨Q c₀, heatTemporalScalarGram_pos_of_ne_zero_internal j a b hab c₀ hcne, ?_⟩
  intro c hc
  exact hmin (by simpa [S, Metric.mem_sphere] using hc)

theorem heatTemporalScalarGram_smul_internal
    (j : ℕ) (a b r : ℝ) (c : Fin (j + 1) → ℝ) :
    (∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * (r • c) i) ^ 2
      ∂(volume.restrict (Ioo a b))) =
      r ^ 2 *
        (∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
          ∂(volume.restrict (Ioo a b))) := by
  have hpoint : ∀ t : ℝ,
      (∑ i : Fin (j + 1), t ^ i.val * (r • c) i) =
        r * (∑ i : Fin (j + 1), t ^ i.val * c i) := by
    intro t
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hpoint, mul_pow]
  rw [integral_const_mul]

theorem heatTemporalScalarGram_lower_internal
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin (j + 1) → ℝ,
        δ * ‖c‖ ^ 2 ≤
          ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
            ∂(volume.restrict (Ioo a b)) := by
  obtain ⟨δ, hδ, hunit⟩ := heatTemporalScalarGram_unit_lower_internal j a b hab
  refine ⟨δ, hδ, ?_⟩
  intro c
  by_cases hc : c = 0
  · subst c
    simp
  · have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    let d : Fin (j + 1) → ℝ := (‖c‖⁻¹ : ℝ) • c
    have hd : ‖d‖ = 1 := by
      simp [d, norm_smul, hnorm]
    have hc_eq : c = (‖c‖ : ℝ) • d := by
      simp [d, smul_smul, hnorm]
    have h := hunit d hd
    calc
      δ * ‖c‖ ^ 2 ≤ ‖c‖ ^ 2 *
          (∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * d i) ^ 2
            ∂(volume.restrict (Ioo a b))) := by
        nlinarith [sq_nonneg ‖c‖]
      _ = ∫ t : ℝ, (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
            ∂(volume.restrict (Ioo a b)) := by
        rw [← heatTemporalScalarGram_smul_internal j a b ‖c‖ d, ← hc_eq]

end SpaceTimeOptimality.Optimality
