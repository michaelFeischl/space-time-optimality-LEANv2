module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Sum of the second coordinate partial derivatives. This is the Euclidean
coordinate Laplacian of a polynomial, independent of the cell boundary. -/
noncomputable def heatCellCoordinateLaplacianInternal (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ((MvPolynomial.pderiv i).toLinearMap).comp
    ((MvPolynomial.pderiv i).toLinearMap)

end SpaceTimeOptimality.Optimality
