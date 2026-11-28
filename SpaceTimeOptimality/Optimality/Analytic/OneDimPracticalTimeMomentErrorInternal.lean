module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimeLocalComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectionContinuousLinearMapInternal

/-! The local temporal price pays for the actual degree-k moment error
in L²(V), including its restriction to a shorter physical interval. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem polynomialRange_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {j k : ℕ} (hjk : j≤k) (a b : ℝ) (hab : a<b) :
    heatHilbertSlabPolynomialClosedSubmodule_internal (E:=V) j a b hab≤
      heatHilbertSlabPolynomialClosedSubmodule_internal k a b hab := by
  rintro w ⟨c,rfl⟩
  let q := heatTemporalPolynomial_ofCoeffs j c
  let d := fun i : Fin (k+1) => q.coeff i.val
  have hd : heatTemporalPolynomial_ofCoeffs k d=q := heatLoadPolynomial_ofCoeffs_eq_internal q k (fun n hn => by
    simp only [q,heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_right (show ¬n<j+1 by omega)])
  refine ⟨d,?_⟩
  apply Lp.ext
  filter_upwards [(heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k d) a b).coeFn_toLp,
    (heatTemporalPolynomial_eval_memLp_internal q a b).coeFn_toLp] with t hp hq
  change heatHilbertSlabPolynomialEvalLp_internal k a b d t=PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k d) at hp
  change heatHilbertSlabPolynomialEvalLp_internal j a b c t=PolynomialModule.eval t q at hq
  exact hp.trans ((congrArg (PolynomialModule.eval t) hd).trans hq.symm)

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

theorem oneDimPracticalTimeMoment_error_le_localPrice_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (u : Lp V 2 μT)
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)
    (a b : ℝ) (hI : (a,b)∈C) :
    let r := oneDimPracticalTimeNodeInternal hC u f hf (a,b)
    (∫ t in Ioo a b, ‖u t-PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1)‖^2)≤(r.2:ℝ) := by
  intro r
  letI := spatialH10DualRieszInnerInternal n₁ D.openDomain
  letI : CompleteSpace (SpatialH10Dual n₁ D.openDomain) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨h0,hab,ht,i,ha,hb⟩ := hC.node_endpoint_bounds_internal a b hI
  obtain ⟨d,hd,_⟩ := hf.existsUnique_derivative_on_subinterval n₁ D.openDomain T P f i ha hab hb
  let μ := volume.restrict (Ioo a b)
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 ht)
  let U := ((Lp.memLp u).mono_measure hμ).toLp u
  let L := oneDimGradientCLM_internal D
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=V) k.val a b hab
  let low := heatHilbertSlabPolynomialProjection_internal (E:=V) (k.val-1) a b hab U
  let B := heatHilbertSlabPolynomialEvalLp_internal k.val a b r.1
  have hr := oneDimPracticalTimeNodeInternal_spec hC u f hf (a,b) hI i ha hb
  have he : S.starProjection U=B := by
    apply S.eq_starProjection_of_mem_of_inner_eq_zero (show B∈S from ⟨r.1,rfl⟩)
    rintro _ ⟨c,rfl⟩
    exact hr.1 c
  have hbest : ‖U-B‖≤‖U-low‖ := by
    rw [← he,← dist_eq_norm,← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
    apply Metric.infDist_le_dist_of_mem
    exact polynomialRange_mono (Nat.sub_le k.val 1) a b hab
      ((heatHilbertSlabPolynomialClosedSubmodule_internal _ _ _ hab).starProjection_apply_mem U)
  have hgrad : ‖L.compLp (U-low)‖=‖U-low‖ := by
    apply le_antisymm (Lp.norm_le_norm_of_ae_le _) (Lp.norm_le_norm_of_ae_le _)
    all_goals
      filter_upwards [L.coeFn_compLp (U-low)] with t h
      rw [h,oneDimGradientCLM_internal_apply,spatialH10_norm_eq_gradientNorm]
      rfl
  have hprice := hr.2 d hd
  rw [heatHilbertSlabPolynomialProjection_compLp_internal] at hprice
  have hn : (∫ t in Ioo a b, ‖u t-PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1)‖^2)=‖U-B‖^2 := by
    rw [← heatLoadSlab_norm_sq_integral_internal a b (U-B)]
    apply integral_congr_ae
    have hB : ⇑B =ᵐ[μ] fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val r.1) := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub U B,hB,((Lp.memLp u).mono_measure hμ).coeFn_toLp] with t hs hb' hu
    exact congrArg (fun v : V => ‖v‖^2) ((congrArg₂ (·-·) hu.symm hb'.symm).trans hs.symm)
  rw [hn]
  change (r.2:ℝ)=‖(L.compLpL 2 μ) U-(L.compLpL 2 μ) low‖^2+_ at hprice
  rw [← map_sub] at hprice
  change (r.2:ℝ)=‖L.compLp (U-low)‖^2+_ at hprice
  rw [hprice,hgrad]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbest 2).trans (le_add_of_nonneg_right (heatSlabDataOscillationInternal_nonneg ..))

end SpaceTimeOptimality.Optimality
