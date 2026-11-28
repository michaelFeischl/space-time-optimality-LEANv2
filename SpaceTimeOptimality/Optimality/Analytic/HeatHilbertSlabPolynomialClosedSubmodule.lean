module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialCoeffEvalLinear
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialClosedRangeInternal
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! The closed subspace of actual polynomial Bochner classes on one positive time slab. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The degree-`≤j` Hilbert-valued temporal polynomial evaluations form a
closed subspace of the actual Bochner L² space on a positive physical slab.
No finite-dimensionality assumption is made on the fiber. -/
noncomputable def heatHilbertSlabPolynomialClosedSubmodule_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (a b : ℝ) (hab : a < b) :
    ClosedSubmodule ℝ (Lp E 2 (volume.restrict (Ioo a b))) :=
  ⟨(heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) j a b).range,
    by
      change IsClosed (Set.range (heatHilbertSlabPolynomialEvalLp_internal
        (E := E) j a b))
      exact heatHilbertSlabPolynomialEvalLp_closed_range_internal j a b hab⟩

end SpaceTimeOptimality.Optimality
