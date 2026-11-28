module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The gradient value of one scalar polynomial in physical planar coordinates. -/

public section

open MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Both coordinates are partial derivatives of the same scalar polynomial. -/
@[expose] noncomputable def searchCellGradientValueInternal
    (q : MvPolynomial (Fin 2) ℝ) (x : NVBPlane) : NVBPlane :=
  WithLp.toLp 2 fun i => MvPolynomial.eval (fun j => x j) (pderiv i q)

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
