module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal

/-! Bochner `L²` membership of finite vector-polynomial evaluation on a
half-open finite time slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Evaluation of any finite normed-real-vector polynomial has a genuine
Bochner `L²` class on a positive half-open slab. -/
theorem heatPolynomialModule_eval_memLp_Ioc_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PolynomialModule ℝ E) (a b : ℝ) (_hab : a < b) :
    MemLp (fun t : ℝ => PolynomialModule.eval t P) 2
      (volume.restrict (Ioc a b)) := by
  have hcont := heatTemporalPolynomial_eval_continuous_internal P
  have hcompact : IsCompact
      ((fun t : ℝ => PolynomialModule.eval t P) '' Icc a b) :=
    isCompact_Icc.image hcont
  obtain ⟨C, hC⟩ := hcompact.isBounded.exists_norm_le
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply hC
  exact ⟨t, Ioc_subset_Icc_self ht, rfl⟩

end SpaceTimeOptimality.Optimality
