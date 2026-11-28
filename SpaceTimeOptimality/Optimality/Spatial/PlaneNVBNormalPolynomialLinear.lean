module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

open MvPolynomial

namespace SpaceTimeOptimality.Optimality

local notation "P" => MvPolynomial (Fin 2) ℝ

/-- Linear polynomial map giving the physical normal derivative. -/
noncomputable def planeNVBNormalPolynomialLinearInternal (N : NVBPlane) : P →ₗ[ℝ] P :=
  ∑ i : Fin 2,N i • (pderiv i).toLinearMap

end SpaceTimeOptimality.Optimality
