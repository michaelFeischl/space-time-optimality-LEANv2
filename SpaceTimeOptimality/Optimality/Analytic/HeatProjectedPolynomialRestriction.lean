module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCoefficientsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionMapInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqAeOnIntervalInternal

/-! Local polynomial reproduction at the Radau nodes in the Radau companion paper, Lemma 3.1. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Time projection preserves every coefficient of an already polynomial restriction. -/
theorem heatProjectedPolynomial_restrict_coefficients_of_ae_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : ℕ) {a b : ℝ} (hab : a < b) (f : Lp E 2 (volume.restrict (Ioo a b)))
    (L : E →L[ℝ] F) (d : Fin (j+1) → F)
    (localPoly : (fun t => L (f t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j d)) :
    let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal j a b hab f).choose
    ∀ i, L (c i) = d i := by
  intro c
  let evalLp := heatHilbertSlabPolynomialEvalLp_internal (E := F) j a b
  have restricted : L.compLp f = evalLp d := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp f, localPoly,
      (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs j d) a b).coeFn_toLp]
      with t mapped same output
    exact mapped.trans (same.trans output.symm)
  have fixed : evalLp d = heatHilbertSlabPolynomialProjection_internal j a b hab (L.compLp f) := by
    apply (heatHilbertSlabPolynomialProjection_eq_iff j a b hab _ _).mpr
    exact ⟨⟨d,rfl⟩,fun e => by rw [restricted,sub_self,inner_zero_left]⟩
  have coeff := (heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal j a b hab f c).mpr
    (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal j a b hab f).choose_spec.1
  let projected := heatHilbertSlabPolynomialEvalLp_internal j a b c
  have eqLp : L.compLp projected = evalLp d := by
    dsimp only [projected]
    rw [coeff,heatHilbertSlabPolynomialProjection_mapCLM_internal]
    exact fixed.symm
  have pointwise := Lp.ext_iff.mp eqLp
  have polynomial : heatTemporalPolynomial_ofCoeffs j (fun i => L (c i)) =
      heatTemporalPolynomial_ofCoeffs j d := by
    apply heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal _ _ a b hab
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [pointwise, L.coeFn_compLp projected,
      (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs j c) a b).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs j d) a b).coeFn_toLp]
      with t same mapped input output
    change projected t = _ at input
    change evalLp d t = _ at output
    have eq := mapped.symm.trans (same.trans output)
    rw [input] at eq
    simpa only [heatTemporalPolynomial_ofCoeffs_eval,map_sum,map_smul] using eq
  intro i
  simpa only [heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_left i.isLt] using
    congrArg (fun q : PolynomialModule ℝ F => q.coeff i.val) polynomial

/-- If a bounded linear restriction of a Bochner datum agrees almost everywhere with a
polynomial, the restriction of its projected polynomial agrees at every time, including
the right endpoint. This evaluates the unique coefficients, so no pointwise choice of
representative of the input affects the conclusion. -/
theorem heatProjectedPolynomial_restrict_of_ae_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : ℕ) {a b : ℝ} (hab : a < b) (f : Lp E 2 (volume.restrict (Ioo a b)))
    (L : E →L[ℝ] F) (d : Fin (j+1) → F)
    (localPoly : (fun t => L (f t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j d)) :
    let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal j a b hab f).choose
    ∀ t : ℝ, L (PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c)) =
      PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j d) := by
  intro c t
  have coeff (i) : L (c i) = d i :=
    heatProjectedPolynomial_restrict_coefficients_of_ae_eq j hab f L d localPoly i
  simp only [heatTemporalPolynomial_ofCoeffs_eval,map_sum,map_smul,coeff]

end SpaceTimeOptimality.Optimality
