module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialSubmodule
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatEndpointZeroPolynomialImageEquality

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The literal endpoint-zero polynomial classes already form the span carrier. -/
theorem heatEndpointZeroTemporalPolynomialSubmodule_mem_iff_image
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (w : Lp Z 2 (volume.restrict (Ioc a b))) :
    w ∈ heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k ↔
      ∃ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) ∧
        PolynomialModule.eval b P = 0 ∧
        w = heatPolynomialModule_evalLp_Ioc_internal a b hab P :=

by exact SpaceTimeOptimality.Optimality.Provider.heatEndpointZeroTemporalPolynomialSubmoduleMemIffImage

end SpaceTimeOptimality.Optimality

