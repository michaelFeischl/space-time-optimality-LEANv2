module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismJointRepresentativeInternal
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Finite simple-function closure of the joint-representative relation. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SpaceTimeOptimality.Optimality

/-- Joint product representatives are closed under addition of nested `L²`
classes. Both a.e. equalities are on the actual measures. -/
theorem heatPrismJointRepresentative_add_internal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]
    (F G : Lp (Lp ℝ 2 ν) 2 μ)
    (f g : α × β → ℝ)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hF : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (F t : Lp ℝ 2 ν) x = f (t, x))
    (hG : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (G t : Lp ℝ 2 ν) x = g (t, x)) :
    ∃ h : α × β → ℝ, MemLp h 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ((F + G) t : Lp ℝ 2 ν) x = h (t, x) := by
  refine ⟨fun z => f z + g z, hf.add hg, ?_⟩
  filter_upwards [Lp.coeFn_add F G, hF, hG] with t ht htF htG
  filter_upwards [Lp.coeFn_add (F t) (G t), htF, htG] with x hx hxF hxG
  rw [ht]
  change ((F t + G t : Lp ℝ 2 ν) x) = f (t, x) + g (t, x)
  rw [hx]
  simp only [Pi.add_apply, hxF, hxG]

/-- Every finite-valued outer Bochner `L²` simple function has a jointly
measurable product `L²` representative with the prescribed spatial slices. -/
theorem heatPrismSimple_jointRepresentative_internal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]
    (F : Lp.simpleFunc (Lp ℝ 2 ν) 2 μ) :
    ∃ f : α × β → ℝ, MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
        ((F : Lp (Lp ℝ 2 ν) 2 μ) t : Lp ℝ 2 ν) x = f (t, x) := by
  refine Lp.simpleFunc.induction (p := 2) (μ := μ) (E := Lp ℝ 2 ν)
    (P := fun F => ∃ f : α × β → ℝ, MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
        ((F : Lp (Lp ℝ 2 ν) 2 μ) t : Lp ℝ 2 ν) x = f (t, x))
    (by norm_num) (by norm_num) ?_ ?_ F
  · intro c A hA hμA
    simpa only [Lp.simpleFunc.coe_indicatorConst] using
      heatPrismIndicator_jointRepresentative_internal μ ν A hA hμA.ne c
  · intro f g hf hg hdisj hF hG
    obtain ⟨f', hf', hsliceF⟩ := hF
    obtain ⟨g', hg', hsliceG⟩ := hG
    simpa only [AddSubgroup.coe_add] using
      heatPrismJointRepresentative_add_internal μ ν
        (SimpleFunc.toLp f hf) (SimpleFunc.toLp g hg)
        f' g' hf' hg' hsliceF hsliceG

end SpaceTimeOptimality.Optimality
