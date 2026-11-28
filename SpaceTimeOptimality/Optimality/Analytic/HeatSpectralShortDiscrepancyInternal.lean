module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralAffineCorrectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationVolterraInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Correction from a short interval's true degree-k moment to the two
physical endpoint values of a scalar stiffness mode. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The oscillation from either physical endpoint is bounded by the
integral of the norm of the weak derivative over the same interval. -/
theorem heatSpectral_endpoint_variation_le_internal {a b : ℝ} (hab : a<b) (v : ℝ→ℝ)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (inc : ∀ x y,a≤x → x≤y → y≤b → v y-v x=∫ t in x..y,(g t:ℝ))
    (e : ℝ) (he : e=a ∨ e=b) (x : ℝ) (hx : x∈Icc a b) :
    ‖v e-v x‖≤∫ t in Ioo a b,‖g t‖ := by
  have hgi : IntervalIntegrable (g : ℝ→ℝ) volume a b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr ((Lp.memLp g).integrable (by norm_num))
  rcases he with ha|hb
  · rw [ha,norm_sub_rev,inc _ _ le_rfl hx.1 hx.2]
    exact heatLoadSlab_primitive_norm_le_integral_norm_internal _ _ hab g x hx
  · rw [hb,inc _ _ hx.1 hx.2 le_rfl]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
    have h := intervalIntegral.integral_mono_interval (f:=fun t => ‖g t‖) (c:=a) (d:=b)
      hx.1 hx.2 le_rfl (Filter.Eventually.of_forall fun _ => norm_nonneg _) hgi.norm
    exact h.trans_eq (by rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo])

/-- A mean-zero absolutely continuous scalar discrepancy with the supplied
weak derivative has both endpoint traces controlled by the same L² derivative. -/
theorem heatSpectral_zeroMean_endpoint_sq_internal {a b : ℝ} (hab : a<b) (v : ℝ→ℝ)
    (hv : ContinuousOn v (Icc a b)) (hm : (∫ t in a..b,v t)=0)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (inc : ∀ x y,a≤x → x≤y → y≤b → v y-v x=∫ t in x..y,(g t:ℝ))
    (e : ℝ) (he : e=a ∨ e=b) : (v e)^2≤(b-a)*‖g‖^2 := by
  let A := ∫ t in Ioo a b, ‖g t‖
  have hA : 0≤A := integral_nonneg fun _ => norm_nonneg _
  have point (x : ℝ) (hx : x∈Icc a b) : ‖v e-v x‖≤A :=
    heatSpectral_endpoint_variation_le_internal hab v g inc e he x hx
  have hc : ContinuousOn (fun x => v e-v x) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.sub hv
  have hI := intervalIntegral.integral_mono_on (μ:=volume) hab.le hc.norm.intervalIntegrable
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => A) volume a b) point
  have hbound := (intervalIntegral.norm_integral_le_integral_norm (f:=fun x => v e-v x) (μ:=volume) hab.le).trans hI
  have vInt : IntervalIntegrable v volume a b := (show ContinuousOn v (uIcc a b) from uIcc_of_le hab.le ▸ hv).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const vInt,hm,sub_zero,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,norm_mul,Real.norm_eq_abs (b-a),abs_of_pos (sub_pos.mpr hab)] at hbound
  have htrace := (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp hbound
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htrace 2
  simpa only [Real.norm_eq_abs,sq_abs] using hsq.trans (heatLoadSlab_integral_norm_sq_le_internal a b hab g)

/-- On a short slab, correcting both moment endpoints by the affine
interpolant costs at most six times the derivative part of its graph error. -/
theorem heatSpectralShort_discrepancy_energy_internal {a s eig : ℝ} (hs : 0<s) (he : 0<eig)
    (hshort : eig*s≤1) (v : ℝ→ℝ) (hv : ContinuousOn v (Icc a (a+s)))
    (hm : (∫ t in a..a+s,v t)=0) (g : Lp ℝ 2 (volume.restrict (Ioo a (a+s))))
    (inc : ∀ x y,a≤x → x≤y → y≤a+s → v y-v x=∫ t in x..y,(g t:ℝ)) :
    let c := heatSpectralAffineCorrectionInternal a s (v a) (v (a+s))
    eig*(∫ t in a..a+s, (c.eval t)^2)+eig⁻¹*(∫ t in a..a+s, (c.derivative.eval t)^2) ≤
      6*eig⁻¹*‖g‖^2 := by
  intro c
  have h1 := heatSpectral_zeroMean_endpoint_sq_internal (show a<a+s by linarith) v hv hm g inc a (.inl rfl)
  have h2 := heatSpectral_zeroMean_endpoint_sq_internal (show a<a+s by linarith) v hv hm g inc (a+s) (.inr rfl)
  have hsum : v a^2+v (a+s)^2≤2*s*‖g‖^2 := by linarith only [h1,h2]
  have hpos := mul_pos he hs
  have hfac : 0≤eig*s+2/(eig*s) := by positivity
  have hsq := pow_le_pow_left₀ hpos.le hshort 2
  have h := heatSpectralAffineCorrection_energy_internal he hs a (v a) (v (a+s))
  refine (h.trans (mul_le_mul_of_nonneg_left hsum hfac)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  field_simp [he.ne',hs.ne']
  nlinarith only [hsq]

end SpaceTimeOptimality.Optimality
