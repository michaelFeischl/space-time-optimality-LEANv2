module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLp
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal

/-! Coefficient and Bochner evaluation laws for temporal polynomials on a physical slab. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem heatHilbertSlabPolynomial_ofCoeffs_sub_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (c d : Fin (j + 1) → E) :
    heatTemporalPolynomial_ofCoeffs j (c - d) =
      heatTemporalPolynomial_ofCoeffs j c - heatTemporalPolynomial_ofCoeffs j d := by
  apply PolynomialModule.ext
  ext k
  change (heatTemporalPolynomial_ofCoeffs j (c - d)).coeff k =
    (heatTemporalPolynomial_ofCoeffs j c).coeff k -
      (heatTemporalPolynomial_ofCoeffs j d).coeff k
  simp only [heatTemporalPolynomial_ofCoeffs_coeff]
  by_cases hk : k < j + 1
  · simp [hk, Pi.sub_apply]
  · simp [hk]

theorem heatHilbertSlabPolynomial_ofCoeffs_smul_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (r : ℝ) (c : Fin (j + 1) → E) :
    heatTemporalPolynomial_ofCoeffs j (r • c) =
      r • heatTemporalPolynomial_ofCoeffs j c := by
  apply PolynomialModule.ext
  ext k
  change (heatTemporalPolynomial_ofCoeffs j (r • c)).coeff k =
    r • (heatTemporalPolynomial_ofCoeffs j c).coeff k
  simp only [heatTemporalPolynomial_ofCoeffs_coeff]
  by_cases hk : k < j + 1
  · simp [hk, Pi.smul_apply]
  · simp [hk]

theorem heatHilbertSlabPolynomial_evalLp_sub_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (c d : Fin (j + 1) → E) :
    heatHilbertSlabPolynomialEvalLp_internal j a b (c - d) =
      heatHilbertSlabPolynomialEvalLp_internal j a b c -
        heatHilbertSlabPolynomialEvalLp_internal j a b d := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let f : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  let g : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j d)
  let h : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j (c - d))
  have hf : MemLp f 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hg : MemLp g 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hh : MemLp h 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hpoint : h = fun t => f t - g t := by
    funext t
    simp only [h, f, g, heatHilbertSlabPolynomial_ofCoeffs_sub_internal, map_sub]
  change hh.toLp h = hf.toLp f - hg.toLp g
  calc
    hh.toLp h = ((hf.sub hg).toLp (fun t => f t - g t)) := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (fun t => congrFun hpoint t)
    _ = _ := MemLp.toLp_sub hf hg

theorem heatHilbertSlabPolynomial_evalLp_smul_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (r : ℝ) (c : Fin (j + 1) → E) :
    heatHilbertSlabPolynomialEvalLp_internal j a b (r • c) =
      r • heatHilbertSlabPolynomialEvalLp_internal j a b c := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let f : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)
  let h : ℝ → E := fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j (r • c))
  have hf : MemLp f 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hh : MemLp h 2 μ := heatTemporalPolynomial_eval_memLp_internal _ a b
  have hpoint : h = r • f := by
    funext t
    simp only [h, f, heatHilbertSlabPolynomial_ofCoeffs_smul_internal, map_smul, Pi.smul_apply]
  change hh.toLp h = r • hf.toLp f
  calc
    hh.toLp h = (hf.const_smul r).toLp (r • f) := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (fun t => congrFun hpoint t)
    _ = _ := MemLp.toLp_const_smul r hf

theorem heatHilbertSlabPolynomial_evalLp_add_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (c d : Fin (j + 1) → E) :
    heatHilbertSlabPolynomialEvalLp_internal j a b (c + d) =
      heatHilbertSlabPolynomialEvalLp_internal j a b c +
        heatHilbertSlabPolynomialEvalLp_internal j a b d := by
  have h := heatHilbertSlabPolynomial_evalLp_sub_internal j a b (c + d) c
  have hc : c + d - c = d := by abel
  rw [hc] at h
  calc
    heatHilbertSlabPolynomialEvalLp_internal j a b (c + d) =
        heatHilbertSlabPolynomialEvalLp_internal j a b (c + d) -
          heatHilbertSlabPolynomialEvalLp_internal j a b c +
          heatHilbertSlabPolynomialEvalLp_internal j a b c := by abel
    _ = heatHilbertSlabPolynomialEvalLp_internal j a b d +
          heatHilbertSlabPolynomialEvalLp_internal j a b c := by rw [← h]
    _ = _ := by abel

end SpaceTimeOptimality.Optimality
