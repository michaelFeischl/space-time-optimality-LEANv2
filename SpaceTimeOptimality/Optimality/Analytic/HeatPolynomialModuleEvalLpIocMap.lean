module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleMemLpOnIocInternal

/-! Canonical `L²` class of a finite vector polynomial on a half-open slab. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Evaluate a finite normed-real-vector polynomial as its canonical
Bochner `L²` class on the half-open interval `(a,b]`. -/
noncomputable def heatPolynomialModule_evalLp_Ioc_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) :
    PolynomialModule ℝ E → Lp E 2 (volume.restrict (Ioc a b)) :=
  fun P => (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).toLp
    (fun t : ℝ => PolynomialModule.eval t P)

end SpaceTimeOptimality.Optimality
