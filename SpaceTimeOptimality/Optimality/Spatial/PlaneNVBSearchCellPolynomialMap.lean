module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialEvalLp
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Actual degree-at-most-`p` scalar bivariate polynomials, evaluated in the
physical coordinates of one NVB triangle, as classes in `L²` of that cell. -/

public section

open MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Actual degree-at-most-p scalar polynomials in L²(B). -/
@[expose] noncomputable def searchPolynomialMapInternal
    (B : TwoDimNVBTriangle) (p : ℕ) :
    restrictTotalDegree (Fin 2) ℝ p →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict B.triangle.closedInterior) :=
  (heatSimplexPolynomialEvalLpInternal 2 B.triangle).comp
    (restrictTotalDegree (Fin 2) ℝ p).subtype

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
