module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectorCharacterization

/-! Squared data oscillation of a supplied Hilbert-valued class on one positive time slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Physical squared duration times the squared L² error of the degree-j
orthogonal time projection of the supplied derivative class. -/
@[expose] noncomputable def heatSlabDataOscillationInternal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) (g : Lp E 2 (volume.restrict (Ioo a b))) : ℝ :=
  (b - a)^2 * ‖g - heatHilbertSlabPolynomialProjector j a b hab g‖^2

end SpaceTimeOptimality.Optimality
