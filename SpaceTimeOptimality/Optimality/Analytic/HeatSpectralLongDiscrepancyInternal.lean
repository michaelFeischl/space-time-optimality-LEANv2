module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortDiscrepancyInternal

/-! Uniform endpoint discrepancy on a long stiffness-mode slab, by
averaging over just the inverse-eigenvalue length adjacent to the endpoint. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem endpointWindow {a b : ℝ} (hab : a<b) (v : ℝ→ℝ) (hv : ContinuousOn v (Icc a b))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (inc : ∀ x y,a≤x → x≤y → y≤b → v y-v x=∫ t in x..y,(g t:ℝ))
    (e : ℝ) (he : e=a ∨ e=b) :
    (b-a)*(v e)^2≤2*(∫ t in Ioo a b,(v t)^2)+2*(b-a)^2*‖g‖^2 := by
  let A := ∫ t in Ioo a b,‖g t‖
  have hA : 0≤A := integral_nonneg fun _ => norm_nonneg _
  have upper (t : ℝ) (ht : t∈Icc a b) : (v e)^2≤2*(v t)^2+2*A^2 := by
    have hdist := heatSpectral_endpoint_variation_le_internal hab v g inc e he t ht
    change ‖v e-v t‖≤A at hdist
    have hs := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    simp only [Real.norm_eq_abs,sq_abs] at hs
    nlinarith only [hs,sq_nonneg (v e-2*v t)]
  have hc : ContinuousOn v (uIcc a b) := uIcc_of_le hab.le ▸ hv
  have hinter : IntervalIntegrable (fun t => 2*(v t)^2) volume a b :=
    (continuousOn_const.mul (hc.pow 2)).intervalIntegrable
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hab.le intervalIntegrable_const
    (hinter.add (intervalIntegrable_const (c:=2*A^2))) upper
  rw [intervalIntegral.integral_add hinter intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo] at hi
  have h2 : A^2≤(b-a)*‖g‖^2 := heatLoadSlab_integral_norm_sq_le_internal a b hab g
  linarith only [hi,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab.le)]

/-- Both endpoints of a long slab have a trace bound independent of
the eigenvalue and the slab length, in the physical broken graph norm. -/
theorem heatSpectralLong_discrepancy_trace_internal {a b eig : ℝ} (hab : a<b) (heig : 0<eig)
    (hlong : 1≤eig*(b-a)) (v : ℝ→ℝ) (hv : ContinuousOn v (Icc a b))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (inc : ∀ x y,a≤x → x≤y → y≤b → v y-v x=∫ t in x..y,(g t:ℝ))
    (e : ℝ) (he : e=a ∨ e=b) :
    (v e)^2≤2*(eig*(∫ t in Ioo a b,(v t)^2)+eig⁻¹*‖g‖^2) := by
  have hlen : eig⁻¹≤b-a := (inv_le_iff_one_le_mul₀ heig).mpr (by simpa only [mul_comm] using hlong)
  have hpos := inv_pos.mpr heig
  obtain ⟨c,d,hac,hcd,hdb,hlen',hside⟩ :
      ∃ c d : ℝ,a≤c ∧ c<d ∧ d≤b ∧ d-c=eig⁻¹ ∧ (e=c ∨ e=d) := by
    rcases he with h|h
    · exact ⟨a,a+eig⁻¹,le_rfl,by linarith,by linarith,by ring,.inl h⟩
    · exact ⟨b-eig⁻¹,b,by linarith,by linarith,le_rfl,by ring,.inr h⟩
  have sub := Ioo_subset_Ioo hac hdb
  have hμ := Measure.restrict_mono_set volume sub
  let G := ((Lp.memLp g).mono_measure hμ).toLp g
  have heq : ⇑G =ᵐ[volume.restrict (Ioo c d)] g := ((Lp.memLp g).mono_measure hμ).coeFn_toLp
  have hinc (x y : ℝ) (hx : c≤x) (hxy : x≤y) (hy : y≤d) : v y-v x=∫ t in x..y,(G t:ℝ) := by
    rw [inc x y (hac.trans hx) hxy (hy.trans hdb),intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (heq.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hx hy))))
  have hi := endpointWindow hcd v (hv.mono (Icc_subset_Icc hac hdb)) G hinc e hside
  rw [hlen'] at hi
  have hvInt : IntegrableOn (fun t => (v t)^2) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp ((show ContinuousOn v (uIcc a b) from uIcc_of_le hab.le ▸ hv).pow 2).intervalIntegrable
  have hvle := setIntegral_mono_set hvInt (Filter.Eventually.of_forall fun t => sq_nonneg (v t)) (Filter.Eventually.of_forall fun _ => (sub ·))
  have hgInt : Integrable (fun t => (g t:ℝ)^2) (volume.restrict (Ioo a b)) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp g).integrable_norm_pow (by decide : 2≠0)
  have hgle := setIntegral_mono_set (f:=fun t => (g t:ℝ)^2) (μ:=volume) hgInt
    (Filter.Eventually.of_forall fun t => sq_nonneg (g t)) (Filter.Eventually.of_forall fun _ => (sub ·))
  have en {c d : ℝ} (z : Lp ℝ 2 (volume.restrict (Ioo c d))) : (∫ t in Ioo c d,(z t:ℝ)^2)=‖z‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using heatLoadSlab_norm_sq_integral_internal c d z
  have low : ‖G‖^2≤‖g‖^2 := by
    rw [← en G,← en g,integral_congr_ae (heq.mono fun t h => congrArg (·^2) h)]
    exact hgle
  have hm := mul_le_mul_of_nonneg_left hi heig.le
  rw [← mul_assoc,mul_inv_cancel₀ heig.ne',one_mul] at hm
  have eqc : eig*(eig⁻¹)^2=eig⁻¹ := by field_simp
  nlinarith only [hm,mul_le_mul_of_nonneg_left hvle heig.le,mul_le_mul_of_nonneg_left low hpos.le,
    congrArg (· * ‖G‖^2) eqc]

end SpaceTimeOptimality.Optimality
