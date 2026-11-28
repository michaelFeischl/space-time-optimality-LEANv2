module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Unique orthogonal projection values in the actual Hilbert-valued slab polynomial range. -/

public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality.Providers

/-- Every actual Bochner L² input has a unique polynomial L² value with
orthogonal residual, including for infinite-dimensional Hilbert fibers. -/
theorem heatHilbertSlabPolynomialProjectionValue_existsUnique
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {j : ℕ} {a b : ℝ} (hab : a < b := by assumption)
    {f : Lp E 2 (volume.restrict (Ioo a b))} :
    ∃! u : Lp E 2 (volume.restrict (Ioo a b)),
      u ∈ (heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b).range ∧
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - u) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  refine ⟨S.starProjection f, ⟨S.starProjection_apply_mem f, ?_⟩, ?_⟩
  · intro d
    exact S.starProjection_inner_eq_zero f _ ⟨d, rfl⟩
  · intro u hu
    apply (S.eq_starProjection_of_mem_of_inner_eq_zero hu.1 ?_).symm
    intro w hw
    obtain ⟨d, rfl⟩ := hw
    exact hu.2 d

end SpaceTimeOptimality.Optimality.Providers
