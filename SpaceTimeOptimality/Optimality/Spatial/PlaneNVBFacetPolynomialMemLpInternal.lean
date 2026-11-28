module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetMeasureInternal
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Square-integrability of physical bivariate polynomial evaluations on a triangle edge. -/

@[expose] public section

open Set MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality

local notation "P" => MvPolynomial (Fin 2) ℝ

theorem planeNVBFacetPolynomial_memLp_internal (t : TwoDimNVBTriangle) (i : Fin 3) (q : P) :
    MemLp (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q) 2 ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) := by
  let F := t.triangle.faceOpposite i
  have hc : Continuous (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q) :=
    q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply (hc.pow 2).continuousOn.integrableOn_of_subset_isCompact F.isCompact_closedInterior F.isClosed_closedInterior.measurableSet Subset.rfl
  rw [t.facet_closedInterior_eq_segment_internal,hausdorffMeasure_segment]
  exact edist_ne_top (F.points 0) (F.points 1)

end SpaceTimeOptimality.Optimality
