module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismJointRepresentativeLimitInternal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Prod

/-! Sequential closedness of the genuine nested/product `L²` slice relation. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SpaceTimeOptimality.Optimality

/-- If matching nested and product `L²` classes converge in their respective
norms, the limiting product class has the prescribed nested slices. -/
theorem heatPrismMatchingSlices_tendsto_internal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]
    (Fseq : ℕ → Lp (Lp ℝ 2 ν) 2 μ) (fseq : ℕ → Lp ℝ 2 (μ.prod ν))
    (F : Lp (Lp ℝ 2 ν) 2 μ) (f : Lp ℝ 2 (μ.prod ν))
    (hF : Tendsto Fseq atTop (𝓝 F))
    (hf : Tendsto fseq atTop (𝓝 f))
    (hmatch : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      (Fseq n t : Lp ℝ 2 ν) x = fseq n (t, x)) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (F t : Lp ℝ 2 ν) x = f (t, x) := by
  obtain ⟨s, hs, houter⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨r, hr, hproduct⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hf.comp (hs.tendsto_atTop))).exists_seq_tendsto_ae
  have hproduct' : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      Tendsto (fun i => fseq (s (r i)) (t, x)) atTop (𝓝 (f (t, x))) :=
    Measure.ae_ae_of_ae_prod hproduct
  have hmatch' : ∀ᵐ t ∂μ, ∀ n, ∀ᵐ x ∂ν,
      (Fseq n t : Lp ℝ 2 ν) x = fseq n (t, x) := ae_all_iff.2 hmatch
  filter_upwards [houter, hproduct', hmatch'] with t htOuter htProduct htMatch
  obtain ⟨q, hq, hinner⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (htOuter.comp (hr.tendsto_atTop))).exists_seq_tendsto_ae
  have hmatchX : ∀ᵐ x ∂ν, ∀ n,
      (Fseq n t : Lp ℝ 2 ν) x = fseq n (t, x) :=
    ae_all_iff.2 htMatch
  filter_upwards [hinner, htProduct, hmatchX] with x hxInner hxProduct hxMatch
  have hprodLimit :
      Tendsto (fun i => fseq (s (r (q i))) (t, x)) atTop (𝓝 (f (t, x))) :=
    hxProduct.comp hq.tendsto_atTop
  have hsame : (fun i => (Fseq (s (r (q i))) t : Lp ℝ 2 ν) x) =
      (fun i => fseq (s (r (q i))) (t, x)) :=
    funext (fun i => hxMatch _)
  change Tendsto (fun i => (Fseq (s (r (q i))) t : Lp ℝ 2 ν) x)
    atTop (𝓝 ((F t : Lp ℝ 2 ν) x)) at hxInner
  rw [hsame] at hxInner
  exact tendsto_nhds_unique hxInner hprodLimit

end SpaceTimeOptimality.Optimality
