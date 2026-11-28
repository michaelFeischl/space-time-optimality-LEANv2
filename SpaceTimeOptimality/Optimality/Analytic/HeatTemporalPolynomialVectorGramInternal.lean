module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramLowerInternal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scalarization of the temporal polynomial Gram form

This proof uses one unit spatial direction selected from the finite
coefficient product. The spatial Hilbert carrier may be infinite-dimensional.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

theorem heatTemporalVectorGram_scalarization_pointwise_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (c : Fin (j + 1) → E) (v : E)
    (hv : ‖v‖ = 1) (t : ℝ) :
    (∑ i : Fin (j + 1), t ^ i.val * ⟪c i, v⟫_ℝ) ^ 2 ≤
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2 := by
  have hinner :
      (∑ i : Fin (j + 1), t ^ i.val * ⟪c i, v⟫_ℝ) =
        ⟪∑ i : Fin (j + 1), t ^ i.val • c i, v⟫_ℝ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
  rw [hinner]
  have h := abs_real_inner_le_norm
    (∑ i : Fin (j + 1), t ^ i.val • c i) v
  rw [hv, mul_one] at h
  nlinarith [sq_abs ⟪∑ i : Fin (j + 1), t ^ i.val • c i, v⟫_ℝ,
    abs_nonneg ⟪∑ i : Fin (j + 1), t ^ i.val • c i, v⟫_ℝ,
    norm_nonneg (∑ i : Fin (j + 1), t ^ i.val • c i)]

/-- The scalar Gram lower bound controls the finite product of coefficients
in any real Hilbert space, including an infinite-dimensional spatial `L²`.
The coefficient product carries its usual supremum norm. -/
theorem heatTemporalVectorGram_lower_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin (j + 1) → E,
        δ * ‖c‖ ^ 2 ≤
          ∫ t : ℝ, ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2
            ∂(volume.restrict (Ioo a b)) := by
  obtain ⟨δ, hδ, hscalar⟩ := heatTemporalScalarGram_lower_internal j a b hab
  refine ⟨δ, hδ, ?_⟩
  intro c
  obtain ⟨i, _, hi⟩ := (Finset.univ (α := Fin (j + 1))).exists_mem_eq_sup
    (by simp) (fun k => ‖c k‖₊)
  have hmax : ‖c‖ = ‖c i‖ := by
    rw [Pi.norm_def]
    exact congrArg (fun x : NNReal => (x : ℝ)) hi
  by_cases hci : c i = 0
  · have hc : c = 0 := norm_eq_zero.mp (by simpa [hci] using hmax)
    subst c
    simp
  · let v : E := (‖c i‖⁻¹ : ℝ) • c i
    have hcinorm : ‖c i‖ ≠ 0 := norm_ne_zero_iff.mpr hci
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, hcinorm]
    let d : Fin (j + 1) → ℝ := fun k => ⟪c k, v⟫_ℝ
    have hdi : d i = ‖c i‖ := by
      simp only [d, v, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hnormd : ‖c‖ ≤ ‖d‖ := by
      rw [hmax, ← hdi]
      exact (by simpa only [Real.norm_eq_abs] using
        (le_abs_self (d i)).trans (norm_le_pi_norm d i))
    have hscalarInt : Integrable
        (fun t : ℝ => (∑ k : Fin (j + 1), t ^ k.val * d k) ^ 2)
        (volume.restrict (Ioo a b)) := by
      have hcont : Continuous
          (fun t : ℝ => (∑ k : Fin (j + 1), t ^ k.val * d k) ^ 2) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hvectorInt : Integrable
        (fun t : ℝ => ‖∑ k : Fin (j + 1), t ^ k.val • c k‖ ^ 2)
        (volume.restrict (Ioo a b)) := by
      have hcont : Continuous
          (fun t : ℝ => ‖∑ k : Fin (j + 1), t ^ k.val • c k‖ ^ 2) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hmono :
        (∫ t : ℝ, (∑ k : Fin (j + 1), t ^ k.val * d k) ^ 2
          ∂(volume.restrict (Ioo a b))) ≤
        ∫ t : ℝ, ‖∑ k : Fin (j + 1), t ^ k.val • c k‖ ^ 2
          ∂(volume.restrict (Ioo a b)) :=
      integral_mono hscalarInt hvectorInt (fun t => by
        exact heatTemporalVectorGram_scalarization_pointwise_internal
          j c v hv t)
    calc
      δ * ‖c‖ ^ 2 ≤ δ * ‖d‖ ^ 2 := by gcongr
      _ ≤ (∫ t : ℝ, (∑ k : Fin (j + 1), t ^ k.val * d k) ^ 2
          ∂(volume.restrict (Ioo a b))) := hscalar d
      _ ≤ _ := hmono

/-- The actual slab `Lp` norm of the finite-coefficient polynomial is the
integral quadratic form controlled above. -/
theorem heatTemporalPolynomial_fromCoeffProduct_evalLp_norm_sq_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ)
    (c : Fin (j + 1) → SpatialL2 n Ω) :
    ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ^ 2 =
      ∫ t : ℝ, ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2
        ∂(volume.restrict (Ioo a b)) := by
  let f : ℝ → SpatialL2 n Ω := fun t =>
    PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  have hf : MemLp f 2 (volume.restrict (Ioo a b)) :=
    heatTemporalPolynomial_eval_memLp_internal
      (heatTemporalPolynomial_ofCoeffs j c) a b
  have hnonneg : 0 ≤ ∫ t : ℝ, ‖f t‖ ^ (2 : ℕ)
      ∂(volume.restrict (Ioo a b)) := integral_nonneg (fun _ => by positivity)
  have hnorm : ‖hf.toLp f‖ =
      Real.sqrt (∫ t : ℝ, ‖f t‖ ^ (2 : ℕ)
        ∂(volume.restrict (Ioo a b))) := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simpa [Real.sqrt_eq_rpow, ENNReal.toReal_ofReal,
      Real.rpow_natCast, Real.rpow_nonneg hnonneg] using
      (rfl : (∫ t : ℝ, ‖f t‖ ^ (2 : ℕ)
        ∂(volume.restrict (Ioo a b))) ^ (2 : ℝ)⁻¹ =
        (∫ t : ℝ, ‖f t‖ ^ (2 : ℕ)
        ∂(volume.restrict (Ioo a b))) ^ (2 : ℝ)⁻¹)
  have heq : (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b =
      hf.toLp f := rfl
  rw [heq, hnorm, Real.sq_sqrt hnonneg]
  simp only [f, heatTemporalPolynomial_ofCoeffs_eval]

/-- A positive slab controls the coefficient product by the actual `Lp`
evaluation norm, uniformly for every spatial `L²` coefficient vector. -/
theorem heatTemporalPolynomial_evalLp_lower_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin (j + 1) → SpatialL2 n Ω,
        δ * ‖c‖ ^ 2 ≤
          ‖(heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b‖ ^ 2 := by
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  obtain ⟨δ, hδ, hbound⟩ :=
    heatTemporalVectorGram_lower_internal (E := SpatialL2 n Ω) j a b hab
  refine ⟨δ, hδ, ?_⟩
  intro c
  rw [heatTemporalPolynomial_fromCoeffProduct_evalLp_norm_sq_internal]
  exact hbound c

end SpaceTimeOptimality.Optimality
