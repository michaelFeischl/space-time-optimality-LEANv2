module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismJointRepresentativeLimitInternal

/-! Matching spatial slices give exactly the nested L² distance on product
classes. Hence nested Cauchy sequences with matching classes have product
limits in the physical L² space. -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SpaceTimeOptimality.Optimality

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]

/-- Matching slices identify the nested and product squared norms. -/
theorem heatPrismMatchingSlices_norm_sq_internal
    (F : Lp (Lp ℝ 2 ν) 2 μ) (f : Lp ℝ 2 (μ.prod ν))
    (hF : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (F t : Lp ℝ 2 ν) x = f (t,x)) :
    ‖F‖^2 = ‖f‖^2 := by
  have hi : Integrable (fun z => ‖f z‖ ^ (2 : ℕ)) (μ.prod ν) :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  calc
    ‖F‖^2 = ∫ t, inner ℝ (F t) (F t) ∂μ := (real_inner_self_eq_norm_sq F).symm
    _ = ∫ t, ∫ x, ‖f (t,x)‖^2 ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with t ht
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [real_inner_self_eq_norm_sq,hx]
    _ = ∫ z, ‖f z‖^2 ∂(μ.prod ν) := (integral_prod _ hi).symm
    _ = ‖f‖^2 := by
      rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ (fun z => (real_inner_self_eq_norm_sq (f z)).symm))

/-- Distance between two genuine joint representatives is the distance
between their outer Bochner classes. -/
theorem heatPrismMatchingSlices_dist_internal
    (F G : Lp (Lp ℝ 2 ν) 2 μ) (f g : Lp ℝ 2 (μ.prod ν))
    (hF : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (F t : Lp ℝ 2 ν) x = f (t,x))
    (hG : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (G t : Lp ℝ 2 ν) x = g (t,x)) :
    dist f g = dist F G := by
  have hd : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ((F-G) t : Lp ℝ 2 ν) x = (f-g) (t,x) := by
    filter_upwards [Lp.coeFn_sub F G, hF, hG, Measure.ae_ae_of_ae_prod (Lp.coeFn_sub f g)] with t h ht ht' hprod
    filter_upwards [Lp.coeFn_sub (F t) (G t), ht, ht', hprod] with x h' h₁ h₂ h₃
    change (F-G) t = F t - G t at h
    change (F t - G t : Lp ℝ 2 ν) x = (F t) x - (G t) x at h'
    change (f-g) (t,x) = f (t,x) - g (t,x) at h₃
    rw [h,h',h₁,h₂,h₃]
  have hs := heatPrismMatchingSlices_norm_sq_internal μ ν (F-G) (f-g) hd
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (F-G),norm_nonneg (f-g)]

/-- For a convergent sequence of nested classes with product representatives,
there are matching product classes along the whole sequence and a product
L² limit. Slice identification of the limit is a separate theorem. -/
theorem heatPrismMatchingSlices_exists_product_limit_internal
    (U : ℕ → Lp (Lp ℝ 2 ν) 2 μ) (F : Lp (Lp ℝ 2 ν) 2 μ) (hU : Tendsto U atTop (𝓝 F))
    (hrepr : ∀ n, ∃ f : α × β → ℝ, MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (U n t : Lp ℝ 2 ν) x = f (t,x)) :
    ∃ (u : ℕ → Lp ℝ 2 (μ.prod ν)) (f : Lp ℝ 2 (μ.prod ν)),
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (U n t : Lp ℝ 2 ν) x = u n (t,x)) ∧ Tendsto u atTop (𝓝 f) := by
  classical
  choose g hg hmatch using hrepr
  let u := fun n => (hg n).toLp (g n)
  have hu (n : ℕ) : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (U n t : Lp ℝ 2 ν) x = u n (t,x) := by
    filter_upwards [hmatch n, Measure.ae_ae_of_ae_prod (hg n).coeFn_toLp] with t ht h
    filter_upwards [ht,h] with x h₁ h₂
    exact h₁.trans h₂.symm
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hU.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (heatPrismMatchingSlices_dist_internal μ ν _ _ _ _ (hu m) (hu n)) ▸ hN m hm n hn⟩
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨u,f,hu,hf⟩

end SpaceTimeOptimality.Optimality
