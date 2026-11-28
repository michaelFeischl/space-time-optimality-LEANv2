module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellCoordinateLaplacian
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialEvalLp

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialUniquenessInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialMemLpInternal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Function.L2Space

/-! Coordinate Laplacians and physical L² evaluations of real multivariate
polynomials on a compact full-dimensional simplex cell. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatSimplexPolynomialEvalLp_ae_internal (n : ℕ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (q : MvPolynomial (Fin n) ℝ) :
    ⇑(heatSimplexPolynomialEvalLpInternal n s q) =ᵐ[volume.restrict s.closedInterior]
      fun x => MvPolynomial.eval (fun i => x i) q :=
  (heatSimplexPolynomial_memLp_internal n s q).coeFn_toLp

end SpaceTimeOptimality.Optimality
