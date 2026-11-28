module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjector
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectorExistsUnique
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatHilbertSlabPolynomialProjectorCharacterization

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

universe u

/-- A candidate is the projected value if and only if it is polynomial and the residual is
orthogonal to every polynomial test of the same allowed degree. -/
theorem heatHilbertSlabPolynomialProjector_apply_eq_iff :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (j : ℕ) (a b : ℝ) (hab : a < b) (f v : Lp E 2 (volume.restrict (Ioo a b))),
      heatHilbertSlabPolynomialProjector j a b hab f = v ↔
        (∃ c : Fin (j + 1) → E, heatHilbertSlabPolynomialEvalLp_internal j a b c = v) ∧
        ∀ d : Fin (j + 1) → E,
          inner ℝ (f - v) (heatHilbertSlabPolynomialEvalLp_internal j a b d) = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatHilbertSlabPolynomialProjector_apply_eq_iff

end SpaceTimeOptimality.Optimality

