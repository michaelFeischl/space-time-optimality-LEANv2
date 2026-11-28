module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjection
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatEndpointComplementProjectionIff

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- Full generator-and-residual characterization of the exact complement projector. -/
theorem heatEndpointComplementProjection_eq_iff
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (g e : Lp Z 2 (volume.restrict (Ioc a b))) :
    e = heatEndpointComplementProjection Z a b hab k g ↔
      (∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0) ∧
      g - e ∈ ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ)ᗮ :=

by exact SpaceTimeOptimality.Optimality.Provider.heatEndpointComplementProjectionEqIff

end SpaceTimeOptimality.Optimality

