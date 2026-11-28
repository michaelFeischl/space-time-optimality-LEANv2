module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialSubmodule
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatEndpointComplementGeneratorIff

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- Orthogonality to the endpoint-zero degree-≤k polynomial space is exactly
orthogonality to every generating polynomial class on the actual half-open slab. -/
theorem heatEndpointZeroTemporalPolynomialSubmodule_mem_orthogonal_iff
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (e : Lp Z 2 (volume.restrict (Ioc a b))) :
    e ∈ (heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ ↔
      ∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatEndpointZeroTemporalPolynomialSubmoduleMemOrthogonalIff

end SpaceTimeOptimality.Optimality

