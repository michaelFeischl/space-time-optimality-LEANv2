module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentH1StabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCharacterization
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationPrimitiveInternal

/-! The derivative residual of an actual physical time moment is controlled
by the actual lower-degree projection residual of the input derivative. -/

public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem open_eval_norm_eq (a b : ℝ) (hab : a < b) (Q : PolynomialModule ℝ E) :
    ‖(heatTemporalPolynomial_eval_memLp_internal Q a b).toLp
        (fun t => PolynomialModule.eval t Q)‖ =
      ‖heatPolynomialModule_evalLp_Ioc_internal a b hab Q‖ := by
  simp only [heatPolynomialModule_evalLp_Ioc_internal, Lp.norm_toLp]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := a) (b := b))]

omit [CompleteSpace E] in
private theorem moment_sub_polynomial
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (u : Lp E 2 (volume.restrict (Ioc a b))) (P Q : PolynomialModule ℝ E)
    (hP : IsHeatTimeMomentOnInternal a b hab k u P)
    (hQ : ∀ m, k < m → Q.coeff m = 0) :
    IsHeatTimeMomentOnInternal a b hab k
      (u - heatPolynomialModule_evalLp_Ioc_internal a b hab Q) (P - Q) := by
  constructor
  · intro m hm
    change P.coeff m - Q.coeff m = 0
    rw [hP.1 m hm, hQ m hm, sub_self]
  · intro S hS
    rw [heatTimeMoment_evalLp_sub_internal]
    have he : u - heatPolynomialModule_evalLp_Ioc_internal a b hab Q -
        (heatPolynomialModule_evalLp_Ioc_internal a b hab P -
          heatPolynomialModule_evalLp_Ioc_internal a b hab Q) =
        u - heatPolynomialModule_evalLp_Ioc_internal a b hab P := by abel
    rw [he]
    exact hP.2 S hS

omit [CompleteSpace E] in
private theorem derivative_eval_sub (P Q : PolynomialModule ℝ E) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P - Q)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) -
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal Q) := by
  have h := heatPolynomialModule_hasDerivAt_eval_internal (P - Q) t
  simp only [map_sub] at h
  exact h.unique ((heatPolynomialModule_hasDerivAt_eval_internal P t).sub
    (heatPolynomialModule_hasDerivAt_eval_internal Q t))

private theorem ftc_sub_polynomial
    (a b : ℝ) (hab : a < b)
    (u : Lp E 2 (volume.restrict (Ioc a b)))
    (g : Lp E 2 (volume.restrict (Ioo a b)))
    (hu : HasSlabLoadDerivativeInternal (u : ℝ → E) a b g)
    (R : PolynomialModule ℝ E) :
    let dR := (heatTemporalPolynomial_eval_memLp_internal
      (heatPolynomialModuleDerivativeInternal R) a b).toLp
      (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal R))
    HasSlabLoadDerivativeInternal
      ((u - heatPolynomialModule_evalLp_Ioc_internal a b hab R :
        Lp E 2 (volume.restrict (Ioc a b))) : ℝ → E) a b (g - dR) := by
  intro dR
  obtain ⟨F, hFc, hFu, hFi⟩ := hu
  have hdom : volume.restrict (Ioo a b) ≤ volume.restrict (Ioc a b) :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  refine ⟨fun t => F t - PolynomialModule.eval t R,
    hFc.sub (heatTemporalPolynomial_eval_continuous_internal R).continuousOn, ?_, ?_⟩
  · filter_upwards [hFu,
      (heatPolynomialModule_eval_memLp_Ioc_internal R a b hab).coeFn_toLp.filter_mono
        (ae_mono hdom),
      (Lp.coeFn_sub u (heatPolynomialModule_evalLp_Ioc_internal a b hab R)).filter_mono
        (ae_mono hdom)] with t hF hR hs
    exact (congrArg₂ (· - ·) hF hR.symm).trans hs.symm
  · intro s hs t ht
    have hgInt : IntervalIntegrable (g : ℝ → E) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp g).integrable (by norm_num))
    have hgs : IntervalIntegrable (g : ℝ → E) volume s t :=
      hgInt.mono_set (by
        simpa only [uIcc_of_le hab.le] using (uIcc_subset_Icc hs ht))
    have hdInt : IntervalIntegrable
        (fun z => PolynomialModule.eval z (heatPolynomialModuleDerivativeInternal R))
        volume s t := (heatTemporalPolynomial_eval_continuous_internal _).intervalIntegrable ..
    have hderiv : (g - dR : Lp E 2 (volume.restrict (Ioo a b))) =ᵐ[
        volume.restrict (Ioo a b)]
        fun z => g z - PolynomialModule.eval z (heatPolynomialModuleDerivativeInternal R) := by
      filter_upwards [Lp.coeFn_sub g dR,
        (heatTemporalPolynomial_eval_memLp_internal
          (heatPolynomialModuleDerivativeInternal R) a b).coeFn_toLp] with z hz hd
      exact hz.trans (congrArg (fun y : E => g z - y) hd)
    have hsub : Ι s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have hmeasure : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    have hrewrite := intervalIntegral.integral_congr_ae_restrict
      (hderiv.filter_mono (ae_mono (hmeasure ▸ Measure.restrict_mono_set volume hsub)))
    have hpoly : (∫ z in s..t,
        PolynomialModule.eval z (heatPolynomialModuleDerivativeInternal R)) =
        PolynomialModule.eval t R - PolynomialModule.eval s R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => heatPolynomialModule_hasDerivAt_eval_internal R z) hdInt
    rw [hrewrite, intervalIntegral.integral_sub hgs hdInt, hpoly, ← hFi s hs t ht]
    change (F t - PolynomialModule.eval t R) - (F s - PolynomialModule.eval s R) =
      (F t - F s) - (PolynomialModule.eval t R - PolynomialModule.eval s R)
    abel

/-- The actual degree-k time moment has a derivative residual controlled
by the degree-(k−1) projection residual of the same input derivative. The
constant depends only on k, uniformly in the interval and Hilbert fiber. -/
theorem heatTimeMomentOn_derivative_residual_sq_le_internal
    (a b : ℝ) (hab : a < b) (k : ℕ) (hk : 1 ≤ k)
    (u : Lp E 2 (volume.restrict (Ioc a b)))
    (P : PolynomialModule ℝ E)
    (hP : IsHeatTimeMomentOnInternal a b hab k u P)
    (g : Lp E 2 (volume.restrict (Ioo a b)))
    (hu : HasSlabLoadDerivativeInternal (u : ℝ → E) a b g) :
    let dP := (heatTemporalPolynomial_eval_memLp_internal
      (heatPolynomialModuleDerivativeInternal P) a b).toLp
      (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))
    ‖g - dP‖ ^ 2 ≤ 2 * (1 + heatTemporalInverseSquaredConstantInternal k) *
      ‖g - heatHilbertSlabPolynomialProjection_internal (k - 1) a b hab g‖ ^ 2 := by
  intro dP
  let L := fun Q : PolynomialModule ℝ E =>
    (heatTemporalPolynomial_eval_memLp_internal Q a b).toLp
      (fun t => PolynomialModule.eval t Q)
  let z := heatHilbertSlabPolynomialProjection_internal (k - 1) a b hab g
  have hp := (heatHilbertSlabPolynomialProjection_eq_iff (k - 1) a b hab g z).mp rfl
  obtain ⟨c, hc⟩ := hp.1
  change heatHilbertSlabPolynomialEvalLp_internal (k - 1) a b c = z at hc
  let q := heatTemporalPolynomial_ofCoeffs (k - 1) c
  have hq : ∀ m, k - 1 < m → q.coeff m = 0 := by
    intro m hm
    rw [show q.coeff m = _ from heatTemporalPolynomial_ofCoeffs_coeff (k - 1) c m]
    exact dite_eq_right (by omega)
  have hqz : L q = z := hc
  let R := heatLoadPolynomialPrimitiveInternal q
  have hR : ∀ m, k < m → R.coeff m = 0 := by
    intro m hm
    exact heatLoadPolynomialPrimitive_coeff_eq_zero_internal q (k - 1) hq m (by omega)
  have hRder (t : ℝ) :
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal R) =
        PolynomialModule.eval t q :=
    (heatPolynomialModule_hasDerivAt_eval_internal R t).unique
      (heatLoadPolynomialPrimitive_hasDerivAt_internal q t)
  have hRz : L (heatPolynomialModuleDerivativeInternal R) = z := by
    apply Eq.trans _ hqz
    apply Lp.ext
    filter_upwards [(heatTemporalPolynomial_eval_memLp_internal
        (heatPolynomialModuleDerivativeInternal R) a b).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal q a b).coeFn_toLp] with t ht hs
    exact ht.trans ((hRder t).trans hs.symm)
  have hdiff : L (heatPolynomialModuleDerivativeInternal (P - R)) =
      dP - L (heatPolynomialModuleDerivativeInternal R) := by
    apply Lp.ext
    filter_upwards [(heatTemporalPolynomial_eval_memLp_internal
        (heatPolynomialModuleDerivativeInternal (P - R)) a b).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal
        (heatPolynomialModuleDerivativeInternal P) a b).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal
        (heatPolynomialModuleDerivativeInternal R) a b).coeFn_toLp,
      Lp.coeFn_sub dP (L (heatPolynomialModuleDerivativeInternal R))] with t ht hp hr hs
    exact ht.trans ((derivative_eval_sub P R t).trans
      ((congrArg₂ (· - ·) hp hr).symm.trans hs.symm))
  have hmoment := moment_sub_polynomial a b hab k u P R hP hR
  have hftc := ftc_sub_polynomial a b hab u g hu R
  change HasSlabLoadDerivativeInternal
    ((u - heatPolynomialModule_evalLp_Ioc_internal a b hab R :
        Lp E 2 (volume.restrict (Ioc a b))) : ℝ → E) a b
    (g - L (heatPolynomialModuleDerivativeInternal R)) at hftc
  have hstable := heatTimeMomentOn_derivative_L2_sq_le_internal a b hab k
    (u - heatPolynomialModule_evalLp_Ioc_internal a b hab R) (P - R) hmoment
    (g - L (heatPolynomialModuleDerivativeInternal R)) hftc
  rw [← open_eval_norm_eq a b hab] at hstable
  change ‖L (heatPolynomialModuleDerivativeInternal (P - R))‖ ^ 2 ≤
    heatTemporalInverseSquaredConstantInternal k *
      ‖g - L (heatPolynomialModuleDerivativeInternal R)‖ ^ 2 at hstable
  rw [hdiff, hRz] at hstable
  have htriangle := pow_le_pow_left₀ (norm_nonneg ((g - z) - (dP - z)))
    (norm_sub_le (g - z) (dP - z)) 2
  have hsquare : ‖(g - z) - (dP - z)‖ ^ 2 ≤
      2 * (‖g - z‖ ^ 2 + ‖dP - z‖ ^ 2) := by
    nlinarith only [htriangle, sq_nonneg (‖g - z‖ - ‖dP - z‖)]
  calc
    ‖g - dP‖ ^ 2 = ‖(g - z) - (dP - z)‖ ^ 2 := by congr 2; abel
    _ ≤ 2 * (‖g - z‖ ^ 2 + ‖dP - z‖ ^ 2) := hsquare
    _ ≤ 2 * (‖g - z‖ ^ 2 + heatTemporalInverseSquaredConstantInternal k *
        ‖g - z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hstable) (by norm_num)
    _ = 2 * (1 + heatTemporalInverseSquaredConstantInternal k) * ‖g - z‖ ^ 2 := by ring

end SpaceTimeOptimality.Optimality
