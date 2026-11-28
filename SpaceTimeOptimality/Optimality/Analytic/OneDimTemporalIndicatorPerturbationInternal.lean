module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedTrialTemporalReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialVectorGramInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreHilbertCoefficientInternal

/-! Uniform Radau stability on physical polynomial slabs and perturbation of the
temporal indicator by the change of discrete solution on a fixed fine slab. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

private noncomputable def unitGram (k : ℕ) : ℝ := (heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose

private theorem unitGram_pos (k : ℕ) : 0 < unitGram k :=
  (heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose_spec.1

private theorem finite_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (p : PolynomialModule ℝ E) (hp : ∀ n, k < n → p.coeff n = 0) (t : ℝ) :
    PolynomialModule.eval t p = ∑ i : Fin (k+1), t^i.val • p.coeff i.val := by
  let c := fun i : Fin (k+1) => p.coeff i.val
  have heq : heatTemporalPolynomial_ofCoeffs k c = p := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n < k+1
    · simp [hn,c]
    · simp [hn,hp n (by omega)]
  exact (congrArg (PolynomialModule.eval t) heq.symm).trans (heatTemporalPolynomial_ofCoeffs_eval k c t)

/-- The same scalar reference Gram constant controls the top coefficient for
every real Hilbert fiber, independently of its dimension. -/
private theorem unit_top_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (c : Fin (k+1) → E) : unitGram k * ‖c (Fin.last k)‖^2 ≤
      ∫ t : ℝ, ‖∑ i : Fin (k+1), t^i.val • c i‖^2 ∂volume.restrict (Ioo 0 1) := by
  let i := Fin.last k
  by_cases hci : c i = 0
  · change unitGram k * ‖c i‖^2 ≤ _
    rw [hci, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact integral_nonneg (fun _ => sq_nonneg _)
  let v := (‖c i‖⁻¹ : ℝ) • c i
  have hne := norm_ne_zero_iff.mpr hci
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hne]
  let d := fun s : Fin (k+1) => inner ℝ (c s) v
  have hdi : d i = ‖c i‖ := by
    simp only [d,v,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hcd : ‖c i‖ ≤ ‖d‖ := by
    rw [← hdi]
    exact (le_abs_self _).trans (norm_le_pi_norm d i)
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (volume.restrict (Ioo 0 1)) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcd 2) (unitGram_pos k).le).trans ?_
  apply ((heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose_spec.2 d).trans
  apply integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop))
  exact heatTemporalVectorGram_scalarization_pointwise_internal k c v hv

private theorem affine_top_coefficients {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (a h : ℝ) (p : PolynomialModule ℝ E) (hp : ∀ n, k < n → p.coeff n = 0) :
    ∃ c : Fin (k+1) → E, c (Fin.last k) = h^k • p.coeff k ∧
      ∀ t : ℝ, (∑ i : Fin (k+1), t^i.val • c i) = PolynomialModule.eval (a+h*t) p := by
  classical
  let A : ℝ[X] := C a + C h * X
  let B : PolynomialModule ℝ E := ∑ i : Fin (k+1), A^i.val • PolynomialModule.single ℝ 0 (p.coeff i.val)
  have hdeg : A.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le h X).trans natDegree_X_le
  have hpow (i : ℕ) : (A^i).natDegree ≤ i := by simpa using natDegree_pow_le_of_le i hdeg
  have ht (i : ℕ) : (A^i).coeff i = h^i := by
    have htop : A.coeff 1 = h := by simp [A]
    simpa only [Nat.mul_one, htop] using (coeff_pow_of_natDegree_le (m := i) hdeg)
  have hc (n : ℕ) : B.coeff n = ∑ i : Fin (k+1), (A^i.val).coeff n • p.coeff i.val := by
    simp only [B,PolynomialModule.coeff_sum,Finsupp.finsetSum_apply,PolynomialModule.smul_single_apply,
      Nat.zero_le,↓reduceIte,Nat.sub_zero]
  have hb (n : ℕ) (hn : k < n) : B.coeff n = 0 := by
    rw [hc]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_eq_zero_of_natDegree_lt ((hpow i.val).trans_lt ((Nat.le_of_lt_succ i.isLt).trans_lt hn)), zero_smul]
  refine ⟨fun i => B.coeff i.val, ?_, ?_⟩
  · change B.coeff k = _
    rw [hc, Finset.sum_eq_single (Fin.last k)]
    · simp only [Fin.val_last,ht]
    · intro i _ hine
      have hlt : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hine (Fin.ext h))
      rw [coeff_eq_zero_of_natDegree_lt ((hpow i.val).trans_lt hlt), zero_smul]
    · simp
  · intro t
    rw [← finite_eval k B hb, finite_eval k p hp]
    simp only [B,map_sum,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul,
      A,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

/-- The defect stability constant is determined by the degree and a single
scalar Gram problem on the unit interval. -/
noncomputable def heatRadauDefectStabilityConstantInternal (j : ℕ) : ℝ :=
  Real.sqrt (heatRadauDefectUnitEnergyInternal j / unitGram (j+2))

theorem heatRadauDefectStabilityConstantInternal_pos (j : ℕ) : 0 < heatRadauDefectStabilityConstantInternal j :=
  Real.sqrt_pos.mpr (div_pos (heatRadauDefectUnitEnergyInternal_pos j) (unitGram_pos _))

private theorem evalLp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a < b) (p : PolynomialModule ℝ E) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab p‖^2 = ∫ t in a..b, ‖PolynomialModule.eval t p‖^2 := by
  let X := heatPolynomialModule_evalLp_Ioc_internal a b hab p
  rw [← real_inner_self_eq_norm_sq X, L2.inner_def, intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  have he := (heatPolynomialModule_eval_memLp_Ioc_internal p a b hab).coeFn_toLp
  filter_upwards [he] with t ht
  change inner ℝ (X t) (X t) = _
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : E => ‖z‖^2) ht

/-- Stability of the actual physical Radau defect on degree-at-most-k polynomials
with a constant common to all slab lengths, positions and real Hilbert fibers. -/
theorem TimePartition.radauPolynomialDefectLpInternal_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {tEnd : {T : ℝ // 0 < T}} (P : TimePartition tEnd) (i : Fin P.slabCount) (j : ℕ)
    (p : PolynomialModule ℝ E) (hp : ∀ n, j+2 < n → p.coeff n = 0) :
    ‖P.radauPolynomialDefectLpInternal i j p‖ ≤ heatRadauDefectStabilityConstantInternal j *
      ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono i.castSucc_lt_succ) p‖ := by
  let k := j+2
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  let h := P.slabLength i
  have hh : 0 < h := P.slabLength_pos i
  obtain ⟨c,hc,he⟩ := affine_top_coefficients k a h p hp
  have hg := unit_top_bound k c
  rw [hc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh.le _), mul_pow] at hg
  simp_rw [he] at hg
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hg
  have hint : h * (∫ t in (0 : ℝ)..1, ‖PolynomialModule.eval (a+h*t) p‖^2) = ∫ t in a..b, ‖PolynomialModule.eval t p‖^2 := by
    have ht := intervalIntegral.smul_integral_comp_add_mul (f := fun t => ‖PolynomialModule.eval t p‖^2)
      (a := (0 : ℝ)) (b := 1) h a
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at ht
    simpa only [show a + h = b by dsimp [a,b,h,TimePartition.slabLength]; ring] using ht
  have hscaled := (mul_le_mul_of_nonneg_left hg hh.le).trans_eq hint
  rw [← evalLp_norm_sq a b (P.cut_strictMono i.castSucc_lt_succ) p] at hscaled
  apply le_of_sq_le_sq _ (mul_nonneg (heatRadauDefectStabilityConstantInternal_pos j).le (norm_nonneg _))
  rw [P.radauPolynomialDefectLpInternal_norm_sq,mul_pow]
  change _ ≤ (Real.sqrt (heatRadauDefectUnitEnergyInternal j / unitGram k))^2 * _
  rw [Real.sq_sqrt (div_nonneg (heatRadauDefectUnitEnergyInternal_pos j).le (unitGram_pos k).le)]
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ (unitGram_pos k)).mpr
  calc
    _ = heatRadauDefectUnitEnergyInternal j * (h * (unitGram k * ((h^k)^2 * ‖p.coeff k‖^2))) := by
      change heatRadauDefectUnitEnergyInternal j * h^(2*(j+2)+1) * ‖p.coeff (j+2)‖^2 * unitGram k = _
      rw [show 2*(j+2)+1 = k*2+1 by dsimp [k]; omega, pow_succ, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (heatRadauDefectUnitEnergyInternal_pos j).le

theorem heatNormDataPerturbation_internal {E : Type*} [NormedAddCommGroup E] (x y : E) (d : ℝ) (hd : 0 ≤ d) :
    |Real.sqrt (‖x‖^2+d) - Real.sqrt (‖y‖^2+d)| ≤ ‖x-y‖ := by
  have mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Real.sqrt (b^2+d) - Real.sqrt (a^2+d) ≤ b-a := by
    have hs : a ≤ Real.sqrt (a^2+d) := by
      calc
        _ = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have hcomp : Real.sqrt (b^2+d) ≤ Real.sqrt (a^2+d) + (b-a) := by
      apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hab))
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) hd)]
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg a) hd),mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hab)]
    linarith
  have upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a^2+d)-Real.sqrt (b^2+d) ≤ |a-b| := by
    by_cases h : b ≤ a
    · exact (mono _ _ hb h).trans (le_abs_self _)
    · have h' := Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ ha (le_of_not_ge h) 2) d)
      rw [add_comm d,add_comm d] at h'
      exact (sub_nonpos.mpr h').trans (abs_nonneg _)
  apply le_trans _ (abs_norm_sub_norm_le x y)
  apply abs_le.mpr
  refine ⟨?_,upper _ _ (norm_nonneg _) (norm_nonneg _)⟩
  have h := upper _ _ (norm_nonneg y) (norm_nonneg x)
  rw [abs_sub_comm] at h
  linarith

theorem TimePartition.radauPolynomialDefectLpInternal_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : {t : ℝ // 0 < t}} (P : TimePartition T) (s : Fin P.slabCount) (j : ℕ)
    (u v : PolynomialModule ℝ E) (hu : ∀ n, j+2<n → u.coeff n = 0)
    (hv : ∀ n, j+2<n → v.coeff n = 0) :
    P.radauPolynomialDefectLpInternal s j u - P.radauPolynomialDefectLpInternal s j v =
      P.radauPolynomialDefectLpInternal s j (u-v) := by
  have hprod (p : PolynomialModule ℝ E) (hp : ∀ n, j+2<n → p.coeff n = 0) :
      ∀ᵐ t ∂volume.restrict (P.slab s), P.radauPolynomialDefectLpInternal s j p t =
        (heatRadauNodalPolynomialInternal (P.rightRadauNode s j)).eval t • p.coeff (j+2) := by
    filter_upwards [P.radauPolynomialDefectLpInternal_ae s j p hp,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := P.cut s.castSucc) (b := P.cut s.succ))] with t ht hm
    exact (ht hm).trans (P.radauDefect_pointwise_internal s j p hp ⟨t,hm⟩)
  have hd (n) (hn : j+2<n) : (u-v).coeff n = 0 := by change u.coeff n-v.coeff n=0; rw [hu n hn,hv n hn,sub_self]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (P.radauPolynomialDefectLpInternal s j u) (P.radauPolynomialDefectLpInternal s j v),
    hprod u hu,hprod v hv,hprod (u-v) hd] with t ht h1 h2 h3
  change _ = _ at ht
  rw [ht,h3]
  change P.radauPolynomialDefectLpInternal s j u t - P.radauPolynomialDefectLpInternal s j v t = _ • (u.coeff _-v.coeff _)
  rw [h1,h2,smul_sub]

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Q R : OneDimSpaceTimeMesh domain rootCount tEnd)

/-- A nonnegative bound for the physical degree-k defect in the actual gradient
fiber. The Gram estimate and the explicit sharp estimate both supply this
property, independently of loads, solutions, time positions and slab lengths. -/
@[expose] def OneDimRadauGradientDefectBoundInternal (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (P : TimePartition tEnd) (s : Fin P.slabCount)
    (W : PolynomialModule ℝ (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)),
    (∀ n, k.val-2+2<n → W.coeff n=0) →
    ‖P.radauPolynomialDefectLpInternal s (k.val-2) W‖ ≤ C *
      ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono s.castSucc_lt_succ) W‖

theorem oneDimRadauGradientDefectBound_gram_internal :
    OneDimRadauGradientDefectBoundInternal domain tEnd k (heatRadauDefectStabilityConstantInternal (k.val-2)) :=
  ⟨(heatRadauDefectStabilityConstantInternal_pos _).le,fun P s W hw => P.radauPolynomialDefectLpInternal_norm_le s _ W hw⟩

theorem oneDimRadauGradientDefectBound_sharp_internal :
    OneDimRadauGradientDefectBoundInternal domain tEnd k (Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1))) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro P s W hw
  have h := P.radauPolynomialDefectLpInternal_norm_le_sharp s (k.val-2) W hw
  have hk : (((k.val-2 : ℕ):ℝ)+2) = (k.val:ℝ) := by exact_mod_cast Nat.sub_add_cancel k.property
  simpa only [hk] using h

private theorem rawPolynomial (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) (s : Fin R.time.slabCount) (hsub : R.time.slab s ⊆ Q.time.slab i) :
    ∃ W : PolynomialModule ℝ (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain),
      (∀ n, k.val-2+2<n → W.coeff n=0) ∧
      R.time.radauDefectInputInternal s W = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R s ∧
      OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u R s
        (R.time.radauPolynomialDefectLpInternal s (k.val-2) W) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let G := oneDimGradientCLM_internal domain
  obtain ⟨U,hU,_,hrep,_⟩ := oneDimRadauSlab_gradientInterpolation_polynomial_internal domain rootCount tEnd Q p k u i
  let W := PolynomialModule.map ℝ G.toLinearMap U
  have hW (n : ℕ) (hn : k.val-2+2<n) : W.coeff n = 0 := by
    change G (U.coeff n) = 0
    rw [hU n (Nat.sub_add_cancel k.property ▸ hn),map_zero]
  let grad := oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R s
  have hw : R.time.radauDefectInputInternal s W = grad := by
    ext t : 1
    change PolynomialModule.eval t.val (PolynomialModule.map ℝ G.toLinearMap U) = G _
    exact (PolynomialModule.eval_map ℝ G.toLinearMap U t.val).trans (congrArg G (hrep ⟨t.val,hsub t.property⟩).symm)
  refine ⟨W,hW,hw,?_⟩
  filter_upwards [R.time.radauPolynomialDefectLpInternal_ae s (k.val-2) W hW] with t ht
  intro hm
  change _ = grad ⟨t,hm⟩ - (R.time.rightRadauInterpolation s (k.val-2) _ grad).val ⟨t,hm⟩
  rw [← hw]
  exact ht hm

/-- For any two actual trials, recomputing the Radau defect on the same fine slab
changes the indicator by at most the physical gradient difference times a constant
depending only on the temporal degree. Any common nonnegative squared data term is allowed. -/
private theorem trialTemporalPerturbationOfBound
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C)
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd R p k)
    (i : Fin Q.time.slabCount) (s : Fin R.time.slabCount) (hsub : R.time.slab s ⊆ Q.time.slab i)
    {d e : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s))}
    (hd : OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u R s d)
    (he : OneDimTrialSlabGradientDefectInternal domain rootCount tEnd R p k v s e) :
    ∃ z : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s)),
      (∀ᵐ t ∂volume.restrict (R.time.slab s), ∀ ht : t ∈ R.time.slab s,
        z t = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd R p k v R s ⟨t,ht⟩ -
          oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R s ⟨t,ht⟩) ∧
      ∀ (x : ℝ), 0 ≤ x → |Real.sqrt (‖e‖^2+x) - Real.sqrt (‖d‖^2+x)| ≤
        C * ‖z‖ := by
  obtain ⟨U,hU,hurep,hu⟩ := rawPolynomial domain rootCount tEnd p k Q R u i s hsub
  obtain ⟨V,hV,hvrep,hv⟩ := rawPolynomial domain rootCount tEnd p k R R v s s Subset.rfl
  let z := heatPolynomialModule_evalLp_Ioc_internal _ _ (R.time.cut_strictMono s.castSucc_lt_succ) (V-U)
  have hVu (n : ℕ) (hn : k.val-2+2 < n) : (V-U).coeff n=0 := by
    change V.coeff n-U.coeff n=0
    rw [hV n hn,hU n hn,sub_self]
  refine ⟨z,?_,?_⟩
  · have hrep := (heatPolynomialModule_eval_memLp_Ioc_internal (V-U) _ _ (R.time.cut_strictMono s.castSucc_lt_succ)).coeFn_toLp
    filter_upwards [hrep] with t ht
    intro hm
    change z t = _
    rw [← hurep,← hvrep]
    exact ht.trans (map_sub (PolynomialModule.eval t) V U)
  · intro x hx
    apply (heatNormDataPerturbation_internal e d x hx).trans
    rw [oneDimFixedTrialSlabGradientDefect_unique_internal domain rootCount tEnd Q p k u R s hd hu,
      oneDimFixedTrialSlabGradientDefect_unique_internal domain rootCount tEnd R p k v R s
        ((oneDimFixedTrialSlabGradientDefect_self_iff_internal domain rootCount tEnd R p k v s e).mpr he) hv,
      TimePartition.radauPolynomialDefectLpInternal_sub _ _ _ V U hV hU]
    exact hC.2 R.time s (V-U) hVu

theorem oneDimTrialTemporalIndicator_perturbationOnSlab_internal
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd R p k)
    (i : Fin Q.time.slabCount) (s : Fin R.time.slabCount) (hsub : R.time.slab s ⊆ Q.time.slab i)
    {d e : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s))}
    (hd : OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u R s d)
    (he : OneDimTrialSlabGradientDefectInternal domain rootCount tEnd R p k v s e) :
    ∃ z : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s)),
      (∀ᵐ t ∂volume.restrict (R.time.slab s), ∀ ht : t ∈ R.time.slab s,
        z t = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd R p k v R s ⟨t,ht⟩ -
          oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R s ⟨t,ht⟩) ∧
      ∀ (x : ℝ), 0 ≤ x → |Real.sqrt (‖e‖^2+x) - Real.sqrt (‖d‖^2+x)| ≤
        heatRadauDefectStabilityConstantInternal (k.val-2) * ‖z‖ :=
  trialTemporalPerturbationOfBound domain rootCount tEnd p k Q R (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) u v i s hsub hd he

variable (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (M N : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load)

/-- On a fine slab, recomputing the discrete solution for the same load and initial
value perturbs the actual temporal indicator by its physical gradient difference.
The derivative in the comparison term is the one used by the fine estimator. -/
private theorem selectedTemporalPerturbationOfBound
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C)
    (i : Fin M.val.time.slabCount) (s : Fin N.val.time.slabCount)
    (hsub : N.val.time.slab s ⊆ M.val.time.slab i) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    ∃ (d z : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s)))
      (w : Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.castSucc) (N.val.time.cut s.succ)))),
      OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k u N.val s d ∧
      HasSlabLoadDerivativeInternal f (N.val.time.cut s.castSucc) (N.val.time.cut s.succ) w ∧
      (∀ᵐ t ∂volume.restrict (N.val.time.slab s), ∀ ht : t ∈ N.val.time.slab s,
        z t = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd N.val p k v N.val s ⟨t,ht⟩ -
          oneDimFixedTrialSlabGradientInternal domain rootCount tEnd M.val p k u N.val s ⟨t,ht⟩) ∧
      |Real.sqrt (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload s).val -
        Real.sqrt (‖d‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _ (N.val.time.cut_strictMono s.castSucc_lt_succ) w)| ≤
        C * ‖z‖ := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro f u v
  obtain ⟨e,w,he,hw,hvalue⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain rootCount tEnd p k
    Cgrad CrCFL Q₀ hQ₀ N load u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain rootCount tEnd Q₀ load).mpr hload) s).choose_spec.1
  obtain ⟨U,_,_,hu⟩ := rawPolynomial domain rootCount tEnd p k M.val N.val u i s hsub
  obtain ⟨z,hz,hbound⟩ := trialTemporalPerturbationOfBound domain rootCount tEnd p k
    M.val N.val hC u v i s hsub hu he
  refine ⟨_,z,w,hu,hw,hz,?_⟩
  apply le_trans (le_of_eq (congrArg (fun y : ℝ => |Real.sqrt y - _|) hvalue))
  exact hbound _ (heatSlabDataOscillationInternal_nonneg _ _ _ _ _)

theorem oneDimRadauModelTimeIndicator_perturbationOnSlab_internal
    (i : Fin M.val.time.slabCount) (s : Fin N.val.time.slabCount)
    (hsub : N.val.time.slab s ⊆ M.val.time.slab i) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    ∃ (d z : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s)))
      (w : Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.castSucc) (N.val.time.cut s.succ)))),
      OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k u N.val s d ∧
      HasSlabLoadDerivativeInternal f (N.val.time.cut s.castSucc) (N.val.time.cut s.succ) w ∧
      (∀ᵐ t ∂volume.restrict (N.val.time.slab s), ∀ ht : t ∈ N.val.time.slab s,
        z t = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd N.val p k v N.val s ⟨t,ht⟩ -
          oneDimFixedTrialSlabGradientInternal domain rootCount tEnd M.val p k u N.val s ⟨t,ht⟩) ∧
      |Real.sqrt (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload s).val -
        Real.sqrt (‖d‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _ (N.val.time.cut_strictMono s.castSucc_lt_succ) w)| ≤
        heatRadauDefectStabilityConstantInternal (k.val-2) * ‖z‖ :=
  selectedTemporalPerturbationOfBound domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) i s hsub

private theorem aggregate_sqrt {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |Real.sqrt (a i) - Real.sqrt (b i)| ≤ C*c i) :
    |Real.sqrt (∑ i, a i) - Real.sqrt (∑ i, b i)| ≤ C * Real.sqrt (∑ i, (c i)^2) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (a i))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (b i))
  have hnx : ‖x‖ = Real.sqrt (∑ i, a i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [x,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ha _)]
  have hny : ‖y‖ = Real.sqrt (∑ i, b i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hb _)]
  rw [← hnx,← hny]
  apply (abs_norm_sub_norm_le x y).trans
  apply le_of_sq_le_sq _ (mul_nonneg hC (Real.sqrt_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa only [PiLp.sub_apply,x,y,PiLp.toLp_apply,sq_abs,mul_pow] using hi

/-- Physical squared gradient difference of the two continuous H¹₀ traces.
Clamping extends the function continuously off the closed model time interval. -/
@[expose] noncomputable def oneDimTrialGradientChangeDensityInternal
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd R p k) : ContinuousMap ℝ ℝ := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let U := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let V := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd R p k v
  let G := oneDimGradientCLM_internal domain
  let π := projIcc 0 tEnd.val tEnd.property.le
  exact ⟨fun t => ‖G (V (π t)) - G (U (π t))‖^2, (((G.continuous.comp (V.continuous.comp continuous_projIcc)).sub
    (G.continuous.comp (U.continuous.comp continuous_projIcc))).norm).pow 2⟩

private theorem gradient_norm_patch
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd R p k)
    (B : Finset (Fin R.time.slabCount))
    (z : (i : B) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab i.val)))
    (hz : ∀ i : B, ∀ᵐ t ∂volume.restrict (R.time.slab i.val), ∀ ht : t ∈ R.time.slab i.val,
      z i t = oneDimFixedTrialSlabGradientInternal domain rootCount tEnd R p k v R i.val ⟨t,ht⟩ -
        oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R i.val ⟨t,ht⟩) :
    (∑ i : B, ‖z i‖^2) = ∫ t in ⋃ i : B, R.time.slab i.val,
      oneDimTrialGradientChangeDensityInternal domain rootCount tEnd p k Q R u v t := by
  let density := oneDimTrialGradientChangeDensityInternal domain rootCount tEnd p k Q R u v
  have hpair : Pairwise (fun i j : B => Disjoint (R.time.slab i.val) (R.time.slab j.val)) :=
    fun _ _ h => R.time.slabs_disjoint _ _ (fun he => h (Subtype.ext he))
  have hmeas (i : B) : MeasurableSet (R.time.slab i.val) := measurableSet_Ioc
  have hi (i : B) : IntegrableOn density (R.time.slab i.val) volume :=
    (density.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_iUnion_fintype hmeas hpair hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq (z i),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz i,ae_restrict_mem (μ := volume) (hmeas i)] with t ht hm
  rw [real_inner_self_eq_norm_sq,ht hm]
  dsimp only [density,oneDimTrialGradientChangeDensityInternal,ContinuousMap.coe_mk]
  rw [projIcc_of_mem _ (oneDimSlab_mem_global_internal R i.val ⟨t,hm⟩)]
  rfl

/-- On every finite collection of actual fine slabs of a reachable mesh, the
difference between the two aggregate temporal indicators is controlled by the
physical L² gradient change on precisely their union. Both selected solutions
use the same load and initial value; the load derivative is taken on each fine slab. -/
theorem oneDimRadauModelTimeIndicator_perturbationOnPatch_of_bound_internal
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C) (hreach : M.val.Reachable k N.val)
    (B : Finset (Fin N.val.time.slabCount)) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    ∃ (d : (s : B) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s.val)))
      (w : (s : B) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ)))),
      (∀ s : B, OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k u N.val s.val (d s) ∧
        HasSlabLoadDerivativeInternal f (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ) (w s)) ∧
      |Real.sqrt (∑ s : B, (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload s.val).val) -
        Real.sqrt (∑ s : B, (‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (N.val.time.cut_strictMono s.val.castSucc_lt_succ) (w s)))| ≤
        C * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
          oneDimTrialGradientChangeDensityInternal domain rootCount tEnd p k M.val N.val u v t) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro f u v
  have hparent (s : B) := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k M.val N.val hreach).2 s.val
  choose i hi _ using hparent
  have step (s : B) := selectedTemporalPerturbationOfBound domain rootCount tEnd p k
    Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload hC (i s) s.val (hi s)
  choose d z w hd hw hz hlocal using step
  refine ⟨d,w,fun s => ⟨hd s,hw s⟩,?_⟩
  rw [← gradient_norm_patch domain rootCount tEnd p k M.val N.val u v B z hz]
  exact aggregate_sqrt _ _ _ (fun s => NNReal.coe_nonneg _) (fun s => add_nonneg (sq_nonneg _)
    (heatSlabDataOscillationInternal_nonneg _ _ _ _ _)) hC.1 hlocal

theorem oneDimRadauModelTimeIndicator_perturbationOnPatch_internal (hreach : M.val.Reachable k N.val)
    (B : Finset (Fin N.val.time.slabCount)) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    ∃ (d : (s : B) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s.val)))
      (w : (s : B) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ)))),
      (∀ s : B, OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k u N.val s.val (d s) ∧
        HasSlabLoadDerivativeInternal f (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ) (w s)) ∧
      |Real.sqrt (∑ s : B, (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload s.val).val) -
        Real.sqrt (∑ s : B, (‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (N.val.time.cut_strictMono s.val.castSucc_lt_succ) (w s)))| ≤
        heatRadauDefectStabilityConstantInternal (k.val-2) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
          oneDimTrialGradientChangeDensityInternal domain rootCount tEnd p k M.val N.val u v t) :=
  oneDimRadauModelTimeIndicator_perturbationOnPatch_of_bound_internal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) hreach B

/-- Finite-patch perturbation with the manuscript’s explicit sharp Radau constant. -/
theorem oneDimRadauModelTimeIndicator_perturbationOnPatch_sharp_internal (hreach : M.val.Reachable k N.val)
    (B : Finset (Fin N.val.time.slabCount)) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    ∃ (d : (s : B) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s.val)))
      (w : (s : B) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ)))),
      (∀ s : B, OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k u N.val s.val (d s) ∧
        HasSlabLoadDerivativeInternal f (N.val.time.cut s.val.castSucc) (N.val.time.cut s.val.succ) (w s)) ∧
      |Real.sqrt (∑ s : B, (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload s.val).val) -
        Real.sqrt (∑ s : B, (‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (N.val.time.cut_strictMono s.val.castSucc_lt_succ) (w s)))| ≤
        Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
          oneDimTrialGradientChangeDensityInternal domain rootCount tEnd p k M.val N.val u v t) :=
  oneDimRadauModelTimeIndicator_perturbationOnPatch_of_bound_internal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_sharp_internal domain tEnd k) hreach B

end SpaceTimeOptimality.Optimality
