module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded pointwise eventual agreement on a finite measure space
implies strong convergence of the corresponding Hilbert L² classes. -/

public section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBCellBubble_tendsto_L2_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ]
    (g : ℕ → X → E) (f : X → E) (hg : ∀ n, MemLp (g n) 2 μ) (hf : MemLp f 2 μ)
    (C : ℝ) (hC : 0≤C) (hb : ∀ n x, ‖g n x‖≤C)
    (he : ∀ x, ∀ᶠ n in atTop, g n x=f x) :
    Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
  let u n := (hg n).toLp (g n) - hf.toLp f
  have hfb (x : X) : ‖f x‖≤C := by
    obtain ⟨n,hn⟩ := (he x).exists
    exact hn ▸ hb n x
  have hnorm (n) : ‖u n‖^2=∫ x, ‖g n x - f x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq (u n),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hg n).toLp (g n)) (hf.toLp f), (hg n).coeFn_toLp,hf.coeFn_toLp] with x hx h₁ h₂
    change inner ℝ (u n x) (u n x) = ‖g n x-f x‖^2
    have hu : u n x = g n x - f x := hx.trans (congrArg₂ (· - ·) h₁ h₂)
    rw [hu,real_inner_self_eq_norm_sq]
  have lim : Tendsto (fun n => ∫ x, ‖g n x-f x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n x => ‖g n x-f x‖^2) (f:=fun _ => (0:ℝ)) (fun _ => (2*C)^2)
      (fun n => ((hg n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)
      (integrable_const _) (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hb' := (norm_sub_le (g n x) (f x)).trans (add_le_add (hb n x) (hfb x))
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono (fun n hn => by simp [hn])))
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp lim
  simpa only [Function.comp_def,← hnorm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

end SpaceTimeOptimality.Optimality
