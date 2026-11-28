module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialSubmodule
public import Mathlib.LinearAlgebra.Span.Defs

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- The literal endpoint-zero polynomial classes already form the span carrier. -/
theorem heatEndpointZeroTemporalPolynomialSubmoduleMemIffImage
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b : ℝ} {hab : a < b} {k : ℕ}
    {w : Lp Z 2 (volume.restrict (Ioc a b))} :
    w ∈ heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k ↔
      ∃ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) ∧
        PolynomialModule.eval b P = 0 ∧
        w = heatPolynomialModule_evalLp_Ioc_internal a b hab P := by
  have hzero :
      heatPolynomialModule_evalLp_Ioc_internal (E := Z) a b hab 0 = 0 := by
    simp [heatPolynomialModule_evalLp_Ioc_internal]
  have hadd (P Q : PolynomialModule ℝ Z) :
      heatPolynomialModule_evalLp_Ioc_internal a b hab (P + Q) =
        heatPolynomialModule_evalLp_Ioc_internal a b hab P +
          heatPolynomialModule_evalLp_Ioc_internal a b hab Q := by
    apply Lp.ext
    filter_upwards [
      (heatPolynomialModule_eval_memLp_Ioc_internal (P + Q) a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp,
      Lp.coeFn_add (heatPolynomialModule_evalLp_Ioc_internal a b hab P)
        (heatPolynomialModule_evalLp_Ioc_internal a b hab Q)]
      with t hsum hP hQ hAdd
    rw [hAdd]
    simpa only [heatPolynomialModule_evalLp_Ioc_internal, Pi.add_apply,
      hsum, hP, hQ] using
      (PolynomialModule.eval t).map_add P Q
  have hsmul (c : ℝ) (P : PolynomialModule ℝ Z) :
      heatPolynomialModule_evalLp_Ioc_internal a b hab (c • P) =
        c • heatPolynomialModule_evalLp_Ioc_internal a b hab P := by
    apply Lp.ext
    filter_upwards [
      (heatPolynomialModule_eval_memLp_Ioc_internal (c • P) a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
      Lp.coeFn_smul c (heatPolynomialModule_evalLp_Ioc_internal a b hab P)]
      with t hscaled hP hScaled
    rw [hScaled]
    simpa only [heatPolynomialModule_evalLp_Ioc_internal, Pi.smul_apply,
      hscaled, hP] using
      (PolynomialModule.eval t).map_smul c P
  let S : Submodule ℝ (Lp Z 2 (volume.restrict (Ioc a b))) := {
    carrier := {w | ∃ P : PolynomialModule ℝ Z,
      (∀ m : ℕ, k < m → P.coeff m = 0) ∧
      PolynomialModule.eval b P = 0 ∧
      w = heatPolynomialModule_evalLp_Ioc_internal a b hab P}
    zero_mem' := by
      refine ⟨0, ?_, ?_, ?_⟩
      · intro m hm
        simp
      · simp
      · simp [hzero]
    add_mem' := by
      rintro x y ⟨P, hPdeg, hPend, rfl⟩ ⟨Q, hQdeg, hQend, rfl⟩
      refine ⟨P + Q, ?_, ?_, ?_⟩
      · intro m hm
        simp [PolynomialModule.coeff_add, hPdeg m hm, hQdeg m hm]
      · simp [map_add, hPend, hQend]
      · exact (hadd P Q).symm
    smul_mem' := by
      rintro c x ⟨P, hPdeg, hPend, rfl⟩
      refine ⟨c • P, ?_, ?_, ?_⟩
      · intro m hm
        change c • P.coeff m = 0
        simp [hPdeg m hm]
      · simp [map_smul, hPend]
      · exact (hsmul c P).symm
  }
  change w ∈ Submodule.span ℝ (S : Set _) ↔ w ∈ S
  rw [Submodule.span_eq]


end SpaceTimeOptimality.Optimality.Provider
