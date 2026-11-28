module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialLe
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous temporal-polynomial evaluation on a finite slab
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Evaluation of a finite `PolynomialModule` is continuous as a function
of real time. -/
theorem heatTemporalPolynomial_eval_continuous_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PolynomialModule ℝ E) :
    Continuous (fun t : ℝ => PolynomialModule.eval t p) := by
  classical
  change Continuous (fun t : ℝ => p.coeff.sum fun i m => t ^ i • m)
  simp only [Finsupp.sum]
  fun_prop

/-- Every vector-valued temporal polynomial has a genuine `L²` class on
the finite open slab, including the degree-bounded subtype's evaluations. -/
theorem heatTemporalPolynomial_eval_memLp_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PolynomialModule ℝ E) (a b : ℝ) :
    MemLp (fun t : ℝ => PolynomialModule.eval t p) 2
      (volume.restrict (Ioo a b)) := by
  have hcont := heatTemporalPolynomial_eval_continuous_internal p
  have hcompact : IsCompact ((fun t : ℝ => PolynomialModule.eval t p) '' Icc a b) :=
    isCompact_Icc.image hcont
  obtain ⟨C, hC⟩ := hcompact.isBounded.exists_norm_le
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) := by infer_instance
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply hC
  exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

end SpaceTimeOptimality.Optimality
