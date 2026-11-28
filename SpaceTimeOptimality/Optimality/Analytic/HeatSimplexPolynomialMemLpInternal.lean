module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- A polynomial evaluation is square integrable on a compact physical simplex. -/
theorem heatSimplexPolynomial_memLp_internal (n : ℕ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (q : MvPolynomial (Fin n) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval (fun i => x i) q) 2
      (volume.restrict s.closedInterior) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      MvPolynomial.eval (fun i => x i) q) :=
    q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    ((hcont.pow 2).continuousOn.integrableOn_compact s.isCompact_closedInterior)

end SpaceTimeOptimality.Optimality
