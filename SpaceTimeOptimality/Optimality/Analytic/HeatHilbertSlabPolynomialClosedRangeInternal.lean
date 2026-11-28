module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLp
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLawsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialVectorGramInternal
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! Norm estimates and closed range for Bochner evaluation of temporal polynomials. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem heatHilbertSlabPolynomial_evalLp_norm_sq_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (c : Fin (j + 1) → E) :
    ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ ^ 2 =
      ∫ t : ℝ, ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2
        ∂(volume.restrict (Ioo a b)) := by
  let f : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  have hf : MemLp f 2 (volume.restrict (Ioo a b)) :=
    heatTemporalPolynomial_eval_memLp_internal _ a b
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
  change ‖hf.toLp f‖ ^ 2 = _
  rw [hnorm, Real.sq_sqrt hnonneg]
  simp only [f, heatTemporalPolynomial_ofCoeffs_eval]

theorem heatHilbertSlabPolynomial_evalLp_upper_norm_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (c : Fin (j + 1) → E) :
    ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ ≤
      Real.sqrt (∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
        ∂(volume.restrict (Ioo a b))) * ‖c‖ := by
  let M : ℝ → ℝ := fun t => ∑ i : Fin (j + 1), |t| ^ i.val
  let B : ℝ := ∫ t : ℝ, M t ^ 2 ∂(volume.restrict (Ioo a b))
  have hMnonneg (t : ℝ) : 0 ≤ M t := by dsimp [M]; positivity
  have hpoint (t : ℝ) :
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ≤ M t * ‖c‖ := by
    calc
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ≤
          ∑ i : Fin (j + 1), ‖t ^ i.val • c i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (j + 1), |t| ^ i.val * ‖c i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ ∑ i : Fin (j + 1), |t| ^ i.val * ‖c‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (by positivity)
      _ = M t * ‖c‖ := by rw [Finset.sum_mul]
  have hpointSq (t : ℝ) :
      ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2 ≤ M t ^ 2 * ‖c‖ ^ 2 := by
    nlinarith [hpoint t, hMnonneg t,
      norm_nonneg (∑ i : Fin (j + 1), t ^ i.val • c i), norm_nonneg c]
  have hvectorInt : Integrable
      (fun t : ℝ => ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2)
      (volume.restrict (Ioo a b)) := by
    have hcont : Continuous
        (fun t : ℝ => ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hmajorInt : Integrable
      (fun t : ℝ => M t ^ 2 * ‖c‖ ^ 2)
      (volume.restrict (Ioo a b)) := by
    have hcont : Continuous (fun t : ℝ => M t ^ 2 * ‖c‖ ^ 2) := by
      dsimp [M]
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hB : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hs : ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ ^ 2 ≤
      B * ‖c‖ ^ 2 := by
    rw [heatHilbertSlabPolynomial_evalLp_norm_sq_internal]
    calc
      (∫ t : ℝ, ‖∑ i : Fin (j + 1), t ^ i.val • c i‖ ^ 2
        ∂(volume.restrict (Ioo a b))) ≤
          ∫ t : ℝ, M t ^ 2 * ‖c‖ ^ 2
            ∂(volume.restrict (Ioo a b)) :=
        integral_mono hvectorInt hmajorInt hpointSq
      _ = B * ‖c‖ ^ 2 := by rw [integral_mul_const]
  have hq : (Real.sqrt B * ‖c‖) ^ 2 = B * ‖c‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB]
  change ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ ≤ Real.sqrt B * ‖c‖
  apply le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg c))
  exact hs.trans_eq hq.symm

theorem heatHilbertSlabPolynomial_evalLp_lower_norm_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Fin (j + 1) → E,
      ‖c‖ ≤ (Real.sqrt δ)⁻¹ * ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ := by
  obtain ⟨δ, hδ, hbound⟩ := heatTemporalVectorGram_lower_internal (E := E) j a b hab
  refine ⟨δ, hδ, ?_⟩
  intro c
  have hq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsq : (Real.sqrt δ * ‖c‖) ^ 2 = δ * ‖c‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
  have hle : Real.sqrt δ * ‖c‖ ≤ ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ := by
    apply le_of_sq_le_sq ?_ (norm_nonneg _)
    exact hsq.trans_le ((heatHilbertSlabPolynomial_evalLp_norm_sq_internal j a b c).trans_ge (hbound c))
  calc
    ‖c‖ ≤ ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ / Real.sqrt δ :=
      (le_div_iff₀ hq).2 (by simpa only [mul_comm] using hle)
    _ = (Real.sqrt δ)⁻¹ * ‖heatHilbertSlabPolynomialEvalLp_internal j a b c‖ := by ring

/-- The finite coefficient evaluation has closed range on every positive slab. -/
theorem heatHilbertSlabPolynomialEvalLp_closed_range_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    IsClosed (Set.range (heatHilbertSlabPolynomialEvalLp_internal
      (E := E) j a b)) := by
  let f : (Fin (j + 1) → E) → Lp E 2 (volume.restrict (Ioo a b)) :=
    heatHilbertSlabPolynomialEvalLp_internal j a b
  let B : ℝ := ∫ t : ℝ, (∑ i : Fin (j + 1), |t| ^ i.val) ^ 2
    ∂(volume.restrict (Ioo a b))
  have hB : 0 ≤ B := integral_nonneg (fun _ => by positivity)
  have hUpper : LipschitzWith
      (⟨Real.sqrt B, Real.sqrt_nonneg B⟩ : NNReal) f := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    change dist (f c) (f d) ≤ Real.sqrt B * dist c d
    rw [dist_eq_norm, dist_eq_norm]
    have hsub := heatHilbertSlabPolynomial_evalLp_sub_internal j a b c d
    change f (c - d) = f c - f d at hsub
    rw [← hsub]
    exact heatHilbertSlabPolynomial_evalLp_upper_norm_internal j a b (c - d)
  obtain ⟨δ, hδ, hLower⟩ := heatHilbertSlabPolynomial_evalLp_lower_norm_internal (E := E) j a b hab
  have hAnti : AntilipschitzWith
      (⟨(Real.sqrt δ)⁻¹, by positivity⟩ : NNReal) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro c d
    change dist c d ≤ (Real.sqrt δ)⁻¹ * dist (f c) (f d)
    rw [dist_eq_norm, dist_eq_norm]
    have hsub := heatHilbertSlabPolynomial_evalLp_sub_internal j a b c d
    change f (c - d) = f c - f d at hsub
    rw [← hsub]
    exact hLower (c - d)
  change IsClosed (Set.range f)
  exact hAnti.isClosed_range hUpper.uniformContinuous

end SpaceTimeOptimality.Optimality
