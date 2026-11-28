module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAS2014ScalarIdentityInput
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauScalarInterpolationBridgeInternal

/-! The cited AS2014 scalar identity specialized to the constructed selected interpolant. -/

@[expose] public section

open Polynomial MeasureTheory intervalIntegral

namespace SpaceTimeOptimality.Optimality

/-- The scalar identity for the actual selected unit interpolant, conditional
on the explicitly cited AS2014 input. -/
theorem heatAS2014ScalarSelectedIdentity_internal
    (hAS : as2014RightRadauScalarUnitIdentity)
    (j : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ j + 2) :
    let R := PolynomialModule.equivPolynomial
      (heatRightRadauScalarInterpolation_internal j p).val
    (∫ t in (0 : ℝ)..1, p.derivative.eval t * R.eval t) =
      (∫ t in (0 : ℝ)..1, p.derivative.eval t * p.eval t) +
        (1 / 2 : ℝ) * (p.eval 0 - R.eval 0) ^ 2 := by
  dsimp only
  apply hAS j p _ hp
    (heatRightRadauScalarInterpolation_poly_degree_lt_internal j p)
  intro i
  simpa only [heatRightRadauScalarUnitNodes_internal] using
    heatRightRadauScalarInterpolation_poly_nodes_internal j p i

end SpaceTimeOptimality.Optimality
