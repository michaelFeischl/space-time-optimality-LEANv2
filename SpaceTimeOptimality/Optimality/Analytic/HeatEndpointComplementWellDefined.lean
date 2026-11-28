module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialOrthogonalIff
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatEndpointComplementWellDefined

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- Every actual-slab `L²` class has exactly one projection orthogonal to
all degree-at-most-`k` temporal polynomials vanishing at the right endpoint,
with an orthogonal residual. -/
theorem heatEndpointComplement_existsUnique
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ∃! e : Lp Z 2 (volume.restrict (Ioc a b)),
      (∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0) ∧
      g - e ∈ ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ)ᗮ :=

by exact SpaceTimeOptimality.Optimality.Provider.heatEndpointComplementExistsUnique

end SpaceTimeOptimality.Optimality

