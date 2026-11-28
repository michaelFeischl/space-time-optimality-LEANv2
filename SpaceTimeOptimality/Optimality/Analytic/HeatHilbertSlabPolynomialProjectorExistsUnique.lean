module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLp
public import Mathlib.MeasureTheory.Function.L2Space
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatHilbertSlabPolynomialProjectorExistsUnique

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

universe u

/-- On each positive time slab there is a unique continuous real-linear operator
whose values are polynomial classes of degree at most `j` and whose residual is
orthogonal to every such polynomial class. -/
theorem heatHilbertSlabPolynomialProjector_existsUnique :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (j : ℕ) (a b : ℝ) (_hab : a < b),
      ∃! P : Lp E 2 (volume.restrict (Ioo a b)) →L[ℝ]
          Lp E 2 (volume.restrict (Ioo a b)),
        ∀ f : Lp E 2 (volume.restrict (Ioo a b)),
          (∃ c : Fin (j + 1) → E,
            heatHilbertSlabPolynomialEvalLp_internal j a b c = P f) ∧
          ∀ d : Fin (j + 1) → E,
            inner ℝ (f - P f) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatHilbertSlabPolynomialProjector_existsUnique

end SpaceTimeOptimality.Optimality

