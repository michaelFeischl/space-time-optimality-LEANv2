module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismIteratedNormInternal
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! A jointly measurable representative for an elementary time indicator with
an arbitrary spatial `L²` coefficient. This is a constructive first step
towards uncurrying a general nested Bochner `L²` class. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SpaceTimeOptimality.Optimality

/-- Each elementary time indicator with a spatial `L²` coefficient has a
genuine product-measure `L²` representative and the prescribed slices. -/
theorem heatPrismIndicator_jointRepresentative_internal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]
    (A : Set α) (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (g : Lp ℝ 2 ν) :
    ∃ f : α × β → ℝ, MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
        (indicatorConstLp 2 hA hμA g t : Lp ℝ 2 ν) x = f (t, x) := by
  let f : α × β → ℝ := (Prod.fst ⁻¹' A).indicator (fun z => g z.2)
  refine ⟨f, ?_, ?_⟩
  · exact (MemLp.comp_snd (Lp.memLp g) μ).indicator
      (hA.preimage measurable_fst).nullMeasurableSet
  · have houter :
        (fun t => (indicatorConstLp 2 hA hμA g t : Lp ℝ 2 ν)) =ᵐ[μ]
          A.indicator (fun _ => g) := indicatorConstLp_coeFn
    filter_upwards [houter] with t ht
    by_cases h : t ∈ A
    · have ht' : (indicatorConstLp 2 hA hμA g t : Lp ℝ 2 ν) = g := by
        simpa [Set.indicator_of_mem h] using ht
      filter_upwards [] with x
      simp [f, ht', h]
    · have ht' : (indicatorConstLp 2 hA hμA g t : Lp ℝ 2 ν) = 0 := by
        simpa [Set.indicator_of_notMem h] using ht
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
      simpa [f, ht', h] using hx

end SpaceTimeOptimality.Optimality
