module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal

/-! Polynomial coefficients of the actual temporal projection. The coefficient
characterization consumes the full value characterization; positive-interval
injectivity then gives a unique coefficient vector, including at degree zero. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Every coefficient vector represents the actual projection precisely when
its polynomial residual is orthogonal to every polynomial test. -/
theorem heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (c : Fin (j + 1) → E) :
    heatHilbertSlabPolynomialEvalLp_internal j a b c =
        heatHilbertSlabPolynomialProjection_internal j a b hab f ↔
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - heatHilbertSlabPolynomialEvalLp_internal j a b c)
          (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  constructor
  · intro hc
    exact ((heatHilbertSlabPolynomialProjection_eq_iff j a b hab f _).mp hc).2
  · intro hc
    exact (heatHilbertSlabPolynomialProjection_eq_iff j a b hab f _).mpr ⟨⟨c, rfl⟩, hc⟩

/-- The actual projection has exactly one polynomial coefficient vector on
every positive interval, for every complete real Hilbert coefficient fiber. -/
theorem heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ∃! c : Fin (j + 1) → E,
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - heatHilbertSlabPolynomialEvalLp_internal j a b c)
          (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  have hp := (heatHilbertSlabPolynomialProjection_eq_iff j a b hab f
    (heatHilbertSlabPolynomialProjection_internal j a b hab f)).mp rfl
  obtain ⟨c, hc⟩ := hp.1
  change heatHilbertSlabPolynomialEvalLp_internal j a b c =
    heatHilbertSlabPolynomialProjection_internal j a b hab f at hc
  refine ⟨c, (heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal
    j a b hab f c).mp hc, ?_⟩
  intro d hd
  apply heatHilbertSlabPolynomialEvalLp_injective_internal j a b hab
  exact ((heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal
    j a b hab f d).mpr hd).trans hc.symm

end SpaceTimeOptimality.Optimality
