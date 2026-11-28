module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDerivativeOnRefinedSlabsInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A coefficientwise Bochner-polynomial primitive for the physical-slab
load-projection estimate. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

noncomputable def heatLoadPolynomialPrimitiveInternal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) : PolynomialModule ℝ E :=
  P.coeff.sum fun m z =>
    PolynomialModule.single ℝ (m+1) (((m+1:ℝ)⁻¹) • z)

/-- Integration raises the last possibly nonzero coefficient by exactly one. -/
theorem heatLoadPolynomialPrimitive_coeff_eq_zero_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) (j : ℕ)
    (hP : ∀ m, j < m → P.coeff m = 0)
    (m : ℕ) (hm : j+1 < m) :
    (heatLoadPolynomialPrimitiveInternal P).coeff m = 0 := by
  classical
  simp only [heatLoadPolynomialPrimitiveInternal,Finsupp.sum,
    PolynomialModule.coeff_sum,Finsupp.finsetSum_apply,PolynomialModule.coeff_single]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ j := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hi) (hP i h)
  apply Finsupp.single_eq_of_ne
  omega

/-- The classical derivative of the evaluated vector polynomial primitive
is exactly the original polynomial, at every real point. -/
theorem heatLoadPolynomialPrimitive_hasDerivAt_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PolynomialModule ℝ E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => PolynomialModule.eval s (heatLoadPolynomialPrimitiveInternal P))
      (PolynomialModule.eval t P) t := by
  have hsum : HasDerivAt
      (∑ m ∈ P.coeff.support, fun s : ℝ => s^(m+1) • ((m+1:ℝ)⁻¹ • P.coeff m))
      (∑ m ∈ P.coeff.support, t^m • P.coeff m) t := by
    apply HasDerivAt.sum
    intro m hm
    convert (hasDerivAt_pow (m+1) t).smul_const (((m+1:ℝ)⁻¹) • P.coeff m) using 1
    have hne : (m+1:ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_add,Nat.cast_one,add_tsub_cancel_right,
      smul_smul]
    have hscalar : ((m : ℝ) + 1) * t ^ m * ((m : ℝ) + 1)⁻¹ = t ^ m := by
      calc
        _ = t ^ m * (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]
    rw [hscalar]
  convert hsum using 1
  · funext s
    unfold heatLoadPolynomialPrimitiveInternal
    change PolynomialModule.eval s
      (∑ m ∈ P.coeff.support, PolynomialModule.single ℝ (m+1)
        (((m+1:ℝ)⁻¹) • P.coeff m)) = _
    rw [map_sum]
    simp only [PolynomialModule.eval_single]
    exact (Finset.sum_apply s P.coeff.support
      (fun m => fun s : ℝ => s ^ (m + 1) • ((m + 1 : ℝ)⁻¹ • P.coeff m))).symm
  · rfl

/-- The constructed polynomial primitive satisfies the physical interval FTC. -/
theorem heatLoadPolynomialPrimitive_integral_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : PolynomialModule ℝ E) (a t : ℝ) :
    (∫ s in a..t, PolynomialModule.eval s P) =
      PolynomialModule.eval t (heatLoadPolynomialPrimitiveInternal P) -
        PolynomialModule.eval a (heatLoadPolynomialPrimitiveInternal P) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => heatLoadPolynomialPrimitive_hasDerivAt_internal P s)
  exact (heatTemporalPolynomial_eval_continuous_internal P).intervalIntegrable a t

/-- Recover a degree-bounded polynomial from its finite coefficient vector. -/
theorem heatLoadPolynomial_ofCoeffs_eq_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) (j : ℕ)
    (hP : ∀ m, j < m → P.coeff m = 0) :
    heatTemporalPolynomial_ofCoeffs j (fun i : Fin (j + 1) => P.coeff i.val) = P := by
  apply PolynomialModule.ext
  ext m
  rw [heatTemporalPolynomial_ofCoeffs_coeff]
  split_ifs with hm
  · rfl
  · exact (hP m (by omega)).symm

/-- The FTC competitor is the polynomial primitive shifted to match the
left endpoint value of the actual continuous load representative. -/
noncomputable def heatLoadPolynomialCompetitorInternal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) (a : ℝ) (c : E) : PolynomialModule ℝ E :=
  PolynomialModule.single ℝ 0 (c - PolynomialModule.eval a (heatLoadPolynomialPrimitiveInternal P)) +
    heatLoadPolynomialPrimitiveInternal P

theorem heatLoadPolynomialCompetitor_coeff_eq_zero_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) (j : ℕ)
    (hP : ∀ m, j < m → P.coeff m = 0)
    (a : ℝ) (c : E) (m : ℕ) (hm : j + 1 < m) :
    (heatLoadPolynomialCompetitorInternal P a c).coeff m = 0 := by
  have hm0 : m ≠ 0 := by omega
  simp only [heatLoadPolynomialCompetitorInternal, PolynomialModule.coeff_add,
    PolynomialModule.coeff_single]
  simp [hm0, heatLoadPolynomialPrimitive_coeff_eq_zero_internal P j hP m hm]

theorem heatLoadPolynomialCompetitor_left_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PolynomialModule ℝ E) (a : ℝ) (c : E) :
    PolynomialModule.eval a (heatLoadPolynomialCompetitorInternal P a c) = c := by
  simp only [heatLoadPolynomialCompetitorInternal, map_add,
    PolynomialModule.eval_single, pow_zero, one_smul]
  abel

/-- The exact FTC increment of the degree-bounded load competitor. -/
theorem heatLoadPolynomialCompetitor_increment_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : PolynomialModule ℝ E) (a t : ℝ) (c : E) :
    PolynomialModule.eval t (heatLoadPolynomialCompetitorInternal P a c) - c =
      ∫ s in a..t, PolynomialModule.eval s P := by
  rw [← heatLoadPolynomialCompetitor_left_internal P a c,
    heatLoadPolynomialPrimitive_integral_internal]
  simp only [heatLoadPolynomialCompetitorInternal, map_add,
    PolynomialModule.eval_single, pow_zero, one_smul]
  abel

/-- A polynomial whose coefficients vanish above `j` belongs to the actual
Hilbert-valued slab projection space, with its Bochner L² evaluation class. -/
theorem heatLoadPolynomial_eval_mem_closed_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : PolynomialModule ℝ E) (j : ℕ)
    (hP : ∀ m, j < m → P.coeff m = 0)
    (a b : ℝ) (hab : a < b) :
    (heatTemporalPolynomial_eval_memLp_internal P a b).toLp
      (fun t => PolynomialModule.eval t P) ∈
      heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab := by
  let c : Fin (j + 1) → E := fun i => P.coeff i.val
  change _ ∈ (heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b).range
  refine ⟨c, ?_⟩
  change heatHilbertSlabPolynomialEvalLp_internal j a b c = _
  unfold heatHilbertSlabPolynomialEvalLp_internal
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall (fun t =>
    congrArg (PolynomialModule.eval t) (heatLoadPolynomial_ofCoeffs_eq_internal P j hP))

/-- The FTC competitor for a degree-`≤j` derivative projection belongs to
every polynomial approximation space of degree at least `j+1`. -/
theorem heatLoadPolynomialCompetitor_eval_mem_closed_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : PolynomialModule ℝ E) (j k : ℕ)
    (hP : ∀ m, j < m → P.coeff m = 0) (hjk : j + 1 ≤ k)
    (a b : ℝ) (hab : a < b) (c : E) :
    (heatTemporalPolynomial_eval_memLp_internal
      (heatLoadPolynomialCompetitorInternal P a c) a b).toLp
      (fun t => PolynomialModule.eval t (heatLoadPolynomialCompetitorInternal P a c)) ∈
      heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k a b hab := by
  apply heatLoadPolynomial_eval_mem_closed_internal _ k _ a b hab
  intro m hm
  exact heatLoadPolynomialCompetitor_coeff_eq_zero_internal P j hP a c m
    (lt_of_le_of_lt hjk hm)

/-- For the actual Bochner load derivative, subtracting the left-value-matched
polynomial competitor leaves exactly the integral of the derivative defect. -/
theorem HasSlabLoadDerivativeInternal.exists_competitor_defect_integral_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ → E} {a b : ℝ} (hab : a < b)
    {g : Lp E 2 (volume.restrict (Ioo a b))}
    (hg : HasSlabLoadDerivativeInternal v a b g)
    (P : PolynomialModule ℝ E) :
    ∃ F : ℝ → E,
      ContinuousOn F (Icc a b) ∧ F =ᵐ[volume.restrict (Ioo a b)] v ∧
      ∀ t ∈ Icc a b,
        F t - PolynomialModule.eval t (heatLoadPolynomialCompetitorInternal P a (F a)) =
          ∫ s in a..t, ((g s : E) - PolynomialModule.eval s P) := by
  obtain ⟨F, hFcont, hFv, hFinc⟩ := hg
  refine ⟨F, hFcont, hFv, ?_⟩
  have hgInt : IntervalIntegrable (g : ℝ → E) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp g).integrable (by norm_num))
  intro t ht
  have hgt : IntervalIntegrable (g : ℝ → E) volume a t :=
    hgInt.mono_set (by simpa only [uIcc_of_le ht.1, uIcc_of_le hab.le] using
      (Icc_subset_Icc (show a ≤ a from le_rfl) ht.2))
  have hPt : IntervalIntegrable (fun s : ℝ => PolynomialModule.eval s P) volume a t :=
    (heatTemporalPolynomial_eval_continuous_internal P).intervalIntegrable a t
  rw [intervalIntegral.integral_sub hgt hPt,
    ← heatLoadPolynomialCompetitor_increment_internal P a t (F a)]
  have hFa : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  rw [← hFinc a hFa t ht]
  abel

end SpaceTimeOptimality.Optimality
