module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjection

/-! Exact temporal Hilbert polynomial projector semantic unit: preparation only. -/

@[expose] public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality.Providers

/-- Complete characterization by the actual polynomial range and every
polynomial orthogonality test, for every input and candidate output. -/
theorem heatHilbertSlabPolynomialProjection_eq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : ℕ} {a b : ℝ} {hab : a < b}
    {f u : Lp E 2 (volume.restrict (Ioo a b))} :
    u = heatHilbertSlabPolynomialProjection_internal j a b hab f ↔
      u ∈ (heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b).range ∧
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - u) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  have hp : S.starProjection f ∈ (heatHilbertSlabPolynomialCoeffEvalLinear_internal
      (E := E) j a b).range ∧ ∀ d : Fin (j + 1) → E,
        inner ℝ (f - S.starProjection f)
          (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 :=
    ⟨S.starProjection_apply_mem f, fun d => S.starProjection_inner_eq_zero f _ ⟨d, rfl⟩⟩
  constructor
  · rintro rfl
    exact hp
  · intro hu
    exact (heatHilbertSlabPolynomialProjectionValue_existsUnique j a b hab f).unique hu hp

end SpaceTimeOptimality.Optimality.Providers
