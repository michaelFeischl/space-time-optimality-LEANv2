module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialOfCoeffs
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal

/-! A finite Hilbert-valued time polynomial as its actual Bochner L² class. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual Bochner L² class of a finite-coefficient Hilbert-valued time polynomial. -/
noncomputable def heatHilbertSlabPolynomialEvalLp_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) (c : Fin (j + 1) → E) :
    Lp E 2 (volume.restrict (Ioo a b)) :=
  (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs j c) a b).toLp
    (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j c))

end SpaceTimeOptimality.Optimality
