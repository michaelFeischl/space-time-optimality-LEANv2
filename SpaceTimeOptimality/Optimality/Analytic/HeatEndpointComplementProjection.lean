module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The continuous real-linear projection onto the exact temporal
endpoint-zero polynomial complement on `(a,b]`. -/
noncomputable def heatEndpointComplementProjection
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ) :
    Lp Z 2 (volume.restrict (Ioc a b)) →L[ℝ]
      Lp Z 2 (volume.restrict (Ioc a b)) :=
  ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).starProjection

end SpaceTimeOptimality.Optimality
