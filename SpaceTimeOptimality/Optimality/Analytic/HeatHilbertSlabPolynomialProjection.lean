module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionValueUnique

/-! Exact temporal Hilbert polynomial projector semantic unit: preparation only. -/

@[expose] public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- The actual Bochner L² orthogonal projection onto the degree-`≤j`
Hilbert-valued polynomial evaluations. -/
noncomputable def heatHilbertSlabPolynomialProjection_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp E 2 (volume.restrict (Ioo a b)) :=
  (heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab).starProjection
end SpaceTimeOptimality.Optimality
