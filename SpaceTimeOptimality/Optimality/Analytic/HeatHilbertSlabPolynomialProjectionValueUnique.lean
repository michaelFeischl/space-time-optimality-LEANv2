module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatHilbertSlabPolynomialProjectionValueUnique

/-! Exact temporal Hilbert polynomial projector semantic unit: preparation only. -/

@[expose] public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- Every actual Bochner L² input has a unique polynomial L² value with
orthogonal residual, including for infinite-dimensional Hilbert fibers. -/
theorem heatHilbertSlabPolynomialProjectionValue_existsUnique
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ∃! u : Lp E 2 (volume.restrict (Ioo a b)),
      u ∈ (heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b).range ∧
      ∀ d : Fin (j + 1) → E,
        inner ℝ (f - u) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 :=

by exact SpaceTimeOptimality.Optimality.Providers.heatHilbertSlabPolynomialProjectionValue_existsUnique

end SpaceTimeOptimality.Optimality

