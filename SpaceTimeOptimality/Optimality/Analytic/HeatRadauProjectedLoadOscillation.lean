module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCoefficientsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayTemporalProjectionPairingInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectFieldProjectionInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionSuccessorOscillationInternal

/-! The actual right-Radau interpolant of the degree-`k` projected load
has a data defect controlled by the degree-`k−2` derivative oscillation. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : {t : ℝ // 0 < t}} (I : TimePartition T)

local notation "μ[" i "]" => volume.restrict (Ioo (I.cut (Fin.castSucc i)) (I.cut (Fin.succ i)))

/-- Apply the selected physical Radau interpolation to the unique polynomial
representing the actual orthogonal projection of the load. -/
noncomputable def TimePartition.radauProjectedLoad (i : Fin I.slabCount) (j : ℕ)
    (f : Lp E 2 μ[i]) : Lp E 2 μ[i] :=
  let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2) _ _
    (I.cut_strictMono i.castSucc_lt_succ) f).choose
  let W := heatTemporalPolynomial_ofCoeffs (j+2) c
  let R := (I.radauInterpolantPolynomialInternal i j W).val
  (heatTemporalPolynomial_eval_memLp_internal R _ _).toLp (fun t => PolynomialModule.eval t R)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem norm_eq_of_ae_measure_eq {μ ν : Measure ℝ}
    (h : μ = ν) (x : Lp E 2 μ) (y : Lp E 2 ν) (he : ⇑x =ᵐ[μ] y) : ‖x‖ = ‖y‖ := by
  subst ν
  exact congrArg norm (Lp.ext he)

/-- On each physical slab the norm of the load minus its Radau-interpolated
projection is bounded by five times the square root of the derivative oscillation. -/
theorem TimePartition.norm_sub_radauProjectedLoad_le (i : Fin I.slabCount) (j : ℕ)
    (f g : Lp E 2 μ[i])
    (h : HasSlabLoadDerivativeInternal (fun t => f t) (I.cut i.castSucc) (I.cut i.succ) g) :
    ‖f - I.radauProjectedLoad i j f‖ ≤
      5 * Real.sqrt (heatSlabDataOscillationInternal j _ _ (I.cut_strictMono i.castSucc_lt_succ) g) := by
  let a := I.cut i.castSucc
  let b := I.cut i.succ
  have hab : a < b := I.cut_strictMono i.castSucc_lt_succ
  let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2) a b hab f).choose
  let W := heatTemporalPolynomial_ofCoeffs (j+2) c
  let w := heatHilbertSlabPolynomialEvalLp_internal (j+2) a b c
  let low := heatHilbertSlabPolynomialProjection_internal (j+1) a b hab f
  let osc := heatSlabDataOscillationInternal j a b hab g
  let out := I.radauProjectedLoad i j f
  have hw : w = heatHilbertSlabPolynomialProjection_internal (j+2) a b hab f :=
    (heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal (j+2) a b hab f c).mpr
      (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2) a b hab f).choose_spec.1
  have hW (m : ℕ) (hm : j+2 < m) : W.coeff m = 0 := by
    simp only [W, heatTemporalPolynomial_ofCoeffs_coeff, dite_eq_right (show ¬ m < j+2+1 by omega)]
  have hhigh : ‖f - w‖ ≤ Real.sqrt osc := by
    apply Real.le_sqrt_of_sq_le
    rw [hw]
    exact heatLoadProjection_sq_le_oscillation_internal ⟨j+2, by omega⟩ a b hab f g h
  have hlow : ‖f - low‖ ≤ Real.sqrt osc :=
    Real.le_sqrt_of_sq_le (heatLoadProjection_successor_sq_le_oscillation_internal j a b hab f g h)
  have hdiff : ‖w - out‖ = ‖I.radauPolynomialDefectLpInternal i j W‖ := by
    have hμ : volume.restrict (Ioo a b) = volume.restrict (I.slab i) := restrict_Ioo_eq_restrict_Ioc
    apply norm_eq_of_ae_measure_eq hμ
    let R := (I.radauInterpolantPolynomialInternal i j W).val
    have hwAE := (heatTemporalPolynomial_eval_memLp_internal W a b).coeFn_toLp
    have hRAE := (heatTemporalPolynomial_eval_memLp_internal R a b).coeFn_toLp
    have hd := I.radauPolynomialDefectLpInternal_ae i j W hW
    filter_upwards [Lp.coeFn_sub w out, hwAE, hRAE, hd.filter_mono (ae_mono hμ.le),
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with t hs hw' hr' hd' ht
    have ht' : t ∈ I.slab i := Ioo_subset_Ioc_self ht
    have hn := (I.radauInterpolantPolynomial_characterization_internal i j W).1 ⟨t, ht'⟩
    change w t = PolynomialModule.eval t W at hw'
    change out t = PolynomialModule.eval t R at hr'
    exact hs.trans ((congrArg₂ (· - ·) hw' (hr'.trans hn)).trans (hd' ht').symm)
  have hd := I.radauDefect_le_field_projection_residual_internal i j W hW f
  change ‖I.radauPolynomialDefectLpInternal i j W‖ ≤
    Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) * (‖w-f‖ + ‖f-low‖) at hd
  have hden : 0 < 2*((j : ℝ)+2)-1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hfactor : Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ hden).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [norm_sub_rev w f, ← hdiff] at hd
  have hrad := hd.trans (mul_le_mul_of_nonneg_right hfactor (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact (norm_sub_le_norm_sub_add_norm_sub f w out).trans (by linarith only [hrad, hhigh, hlow])

/-- Summation over the partition gives the data defect bound with a constant
independent of the number and lengths of the slabs and of the degree. -/
theorem TimePartition.radauProjectedLoad_defect_le_oscillation (j : ℕ)
    (f g : (i : Fin I.slabCount) → Lp E 2 μ[i])
    (h : ∀ i, HasSlabLoadDerivativeInternal (fun t => f i t) (I.cut i.castSucc) (I.cut i.succ) (g i)) :
    Real.sqrt (∑ i, ‖f i - I.radauProjectedLoad i j (f i)‖^2) ≤
      5 * Real.sqrt (∑ i, heatSlabDataOscillationInternal j _ _
        (I.cut_strictMono i.castSucc_lt_succ) (g i)) := by
  let osc (i : Fin I.slabCount) := heatSlabDataOscillationInternal j _ _
    (I.cut_strictMono i.castSucc_lt_succ) (g i)
  have hosc i : 0 ≤ osc i := heatSlabDataOscillationInternal_nonneg ..
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (5 * Real.sqrt (∑ i, osc i))^2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hosc i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (I.norm_sub_radauProjectedLoad_le i j (f i) (g i) (h i)) 2
  change _ ≤ (5 * Real.sqrt (osc i))^2 at hsq
  rwa [mul_pow, Real.sq_sqrt (hosc i)] at hsq

/-- The assembled interpolant is the unique global Bochner class with the
prescribed projected Radau values on every slab. Its actual global defect
satisfies the temporal oscillation bound of equation `Radau_data_defect_bound`. -/
theorem TimePartition.existsUnique_radauProjectedLoad_global (j : ℕ)
    (f : Lp E 2 (volume.restrict (Ioo 0 T.val))) (g : (i : Fin I.slabCount) → Lp E 2 μ[i])
    (h : ∀ i, HasSlabLoadDerivativeInternal f (I.cut i.castSucc) (I.cut i.succ) (g i)) :
    ∃! v : Lp E 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, I.overlayOpenRestrictInternal i v =
        I.radauProjectedLoad i j (I.overlayOpenRestrictInternal i f)) ∧
      ‖f - v‖ ≤ 5 * Real.sqrt (∑ i, heatSlabDataOscillationInternal j _ _
        (I.cut_strictMono i.castSucc_lt_succ) (g i)) := by
  let F i := I.overlayOpenRestrictInternal i f
  let A i := I.radauProjectedLoad i j (F i)
  have hA i : MemLp (A i) 2 (volume.restrict (I.slab i)) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact Lp.memLp _
  obtain ⟨v, hv, _⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal
    T I (fun i => (hA i).toLp _)
  have hrestr i : I.overlayOpenRestrictInternal i v = A i := by
    have he : ⇑v =ᵐ[volume.restrict (I.slab i)] ⇑(A i) :=
      (MemLp.toLp_eq_toLp_iff ..).mp (hv i)
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i] at he
    exact Lp.ext ((MemLp.coeFn_toLp ((Lp.memLp v).mono_measure
      (heatTimeSlabMeasure_le_global_internal T I i))).trans he)
  have hlocal i : HasSlabLoadDerivativeInternal (F i) (I.cut i.castSucc) (I.cut i.succ) (g i) := by
    obtain ⟨u, hu, he, hinc⟩ := h i
    exact ⟨u, hu, he.trans (MemLp.coeFn_toLp ((Lp.memLp f).mono_measure
      (heatTimeSlabMeasure_le_global_internal T I i))).symm, hinc⟩
  refine ⟨v, ⟨hrestr, ?_⟩, ?_⟩
  · have hb := I.radauProjectedLoad_defect_le_oscillation j F g hlocal
    have he := I.norm_sq_sum_open_restrictions_internal (f-v)
    simp_rw [I.overlayOpenRestrict_sub_internal, hrestr] at he
    rw [← Real.sqrt_sq (norm_nonneg (f-v)), he]
    exact hb
  · intro z hz
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [I.norm_sq_sum_open_restrictions_internal]
    apply Finset.sum_eq_zero
    intro i _
    rw [I.overlayOpenRestrict_sub_internal, hz.1 i, hrestr, sub_self, norm_zero, zero_pow (by decide)]

end SpaceTimeOptimality.Optimality
