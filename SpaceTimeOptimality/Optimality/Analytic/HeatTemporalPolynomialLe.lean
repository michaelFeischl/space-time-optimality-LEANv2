module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Spatial L²-valued temporal polynomials of bounded degree
-/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- An `L²(Ω)`-valued temporal polynomial with every coefficient above `j`
equal to zero. Its coefficients are the actual `PolynomialModule` coefficients. -/
def HeatTemporalPolynomialLe (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) (j : ℕ) : Type :=
  {p : PolynomialModule ℝ (SpatialL2 n Ω) //
    ∀ k : ℕ, j < k → p.coeff k = 0}

end SpaceTimeOptimality.Optimality
