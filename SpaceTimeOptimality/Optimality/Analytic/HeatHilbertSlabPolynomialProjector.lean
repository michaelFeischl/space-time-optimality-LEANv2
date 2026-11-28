module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! The temporal orthogonal projector onto Hilbert-valued polynomial classes on one interval. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

universe u

/-- Orthogonal projection in Bochner L² onto the degree-at-most-`j` polynomial classes. -/
noncomputable def heatHilbertSlabPolynomialProjector
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp E 2 (volume.restrict (Ioo a b)) :=
  (heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab).starProjection

end SpaceTimeOptimality.Optimality
