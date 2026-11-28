module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The span of actual-slab `L²` classes of degree-at-most-`k` temporal polynomials
whose polynomial value at the right endpoint is zero. -/
noncomputable def heatEndpointZeroTemporalPolynomialSubmodule
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a b : ℝ) (hab : a < b) (k : ℕ) :
    Submodule ℝ (Lp Z 2 (volume.restrict (Ioc a b))) :=
  Submodule.span ℝ {w | ∃ P : PolynomialModule ℝ Z,
    (∀ m : ℕ, k < m → P.coeff m = 0) ∧
    PolynomialModule.eval b P = 0 ∧
    w = heatPolynomialModule_evalLp_Ioc_internal a b hab P}

end SpaceTimeOptimality.Optimality
