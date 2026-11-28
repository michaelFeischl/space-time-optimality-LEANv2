module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildStepIndex

/-! Best approximation of the load derivative on physical child slabs and contraction
of the squared data oscillation under an actual equal time subdivision. -/

public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restriction of a Bochner class to a geometric subinterval. -/
noncomputable def heatSubintervalL2RestrictInternal {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (g : Lp E 2 (volume.restrict (Ioo a b))) : Lp E 2 (volume.restrict (Ioo c d)) :=
  ((Lp.memLp g).mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo hac hdb))).toLp g

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem heatSubintervalL2RestrictInternal_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (g : Lp E 2 (volume.restrict (Ioo a b))) :
    ⇑(heatSubintervalL2RestrictInternal hac hdb g) =ᵐ[volume.restrict (Ioo c d)] g :=
  MemLp.coeFn_toLp _

/-- Restriction preserves the derivative of the very same load and its continuous primitive. -/
theorem HasSlabLoadDerivativeInternal.restrictL2_internal {a b c d : ℝ} {v : ℝ → E}
    {g : Lp E 2 (volume.restrict (Ioo a b))} (hg : HasSlabLoadDerivativeInternal v a b g)
    (hac : a ≤ c) (hdb : d ≤ b) :
    HasSlabLoadDerivativeInternal v c d (heatSubintervalL2RestrictInternal hac hdb g) := by
  obtain ⟨F,hF,hv,hinc⟩ := hg
  refine ⟨F,hF.mono (Icc_subset_Icc hac hdb), hv.filter_mono
    (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hac hdb))), ?_⟩
  intro s hs t ht
  rw [hinc s (Icc_subset_Icc hac hdb hs) t (Icc_subset_Icc hac hdb ht)]
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : Ι s t ⊆ Icc c d := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have heq : volume.restrict (Icc c d) = volume.restrict (Ioo c d) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  exact (heatSubintervalL2RestrictInternal_ae hac hdb g).symm.filter_mono
    (ae_mono (heq ▸ Measure.restrict_mono_set volume hsub))

omit [CompleteSpace E] in
private theorem slab_norm_sq_integral {c d : ℝ} (hcd : c ≤ d)
    (f : Lp E 2 (volume.restrict (Ioo c d))) :
    ‖f‖^2 = ∫ t in c..d, ‖f t‖^2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def, intervalIntegral.integral_of_le hcd,
    integral_Ioc_eq_integral_Ioo]
  simp only [real_inner_self_eq_norm_sq]

/-- On a physical child, the best degree-j projection error is bounded by the
parent projection error integrated over precisely that child. -/
theorem heatSlabDataOscillationInternal_subinterval_le {a b c d : ℝ}
    (j : ℕ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatSlabDataOscillationInternal j c d hcd (heatSubintervalL2RestrictInternal hac hdb g) ≤
      (d-c)^2 * ∫ t in c..d, ‖(g - heatHilbertSlabPolynomialProjection_internal j a b
        (hac.trans_lt (hcd.trans_le hdb)) g) t‖^2 := by
  let hab := hac.trans_lt (hcd.trans_le hdb)
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  let V := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j c d hcd
  let w := heatSubintervalL2RestrictInternal hac hdb g
  let P := S.starProjection g
  have hP := S.starProjection_apply_mem g
  change ∃ v, heatHilbertSlabPolynomialEvalLp_internal j a b v = P at hP
  obtain ⟨v,hv⟩ := hP
  let q := heatHilbertSlabPolynomialEvalLp_internal j c d v
  have hq : q ∈ V := ⟨v,rfl⟩
  have hbest : ‖w - V.starProjection w‖ ≤ ‖w-q‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, V.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hq
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hac hdb))
  have hp : ⇑P =ᵐ[volume.restrict (Ioo a b)]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j v) := by
    rw [← hv]
    exact MemLp.coeFn_toLp _
  have hqev : ⇑q =ᵐ[volume.restrict (Ioo c d)]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs j v) := MemLp.coeFn_toLp _
  have heq : ⇑(w-q) =ᵐ[volume.restrict (Ioo c d)] ⇑(g-P) := by
    filter_upwards [Lp.coeFn_sub w q, (Lp.coeFn_sub g P).filter_mono hμ,
      heatSubintervalL2RestrictInternal_ae hac hdb g, hp.filter_mono hμ, hqev] with t h₁ h₂ h₃ h₄ h₅
    change w t = g t at h₃
    exact h₁.trans (by simpa only [Pi.sub_apply, h₃, h₄, h₅] using h₂.symm)
  have henergy : ‖w-q‖^2 = ∫ t in c..d, ‖(g-P) t‖^2 := by
    rw [slab_norm_sq_integral hcd.le, intervalIntegral.integral_of_le hcd.le,
      intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (heq.mono (fun t ht => by simp only [ht]))
  rw [heatSlabDataOscillationInternal_eq]
  change (d-c)^2 * ‖w - V.starProjection w‖^2 ≤ _
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hbest 2).trans_eq henergy) (sq_nonneg _)

/-- An unchanged physical interval preserves the data term exactly. -/
theorem heatSlabDataOscillationInternal_restrict_self {a b : ℝ} (j : ℕ) (hab : a < b)
    (g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatSlabDataOscillationInternal j a b hab (heatSubintervalL2RestrictInternal le_rfl le_rfl g) =
      heatSlabDataOscillationInternal j a b hab g := by
  have h : heatSubintervalL2RestrictInternal le_rfl le_rfl g = g :=
    Lp.ext (heatSubintervalL2RestrictInternal_ae le_rfl le_rfl g)
  rw [h]

/-- The data terms on a contiguous subdivision contract with the square of
any common upper bound for the physical child lengths. -/
theorem heatSlabDataOscillationInternal_partition_le {a b L : ℝ} {n : ℕ} (j : ℕ)
    (hab : a < b) (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (h₀ : z 0 = a) (hₙ : z (Fin.last n) = b)
    (hL : ∀ s : Fin n, z s.succ - z s.castSucc ≤ L)
    (g : Lp E 2 (volume.restrict (Ioo a b))) :
    (∑ s : Fin n, heatSlabDataOscillationInternal j (z s.castSucc) (z s.succ)
      (hz s.castSucc_lt_succ) (heatSubintervalL2RestrictInternal
        (h₀ ▸ hz.monotone (Fin.zero_le s.castSucc)) (hₙ ▸ hz.monotone (Fin.le_last s.succ)) g)) ≤
      L^2 * ‖g - heatHilbertSlabPolynomialProjection_internal j a b hab g‖^2 := by
  let e := g - heatHilbertSlabPolynomialProjection_internal j a b hab g
  let F := fun t : ℝ => ∫ x in a..t, ‖e x‖^2
  have he : IntegrableOn (fun x : ℝ => ‖e x‖^2) (Ioo a b) := (Lp.memLp e).integrable_norm_pow (by decide)
  have hleft (s : Fin (n+1)) : a ≤ z s := h₀ ▸ hz.monotone (Fin.zero_le s)
  have hright (s : Fin (n+1)) : z s ≤ b := hₙ ▸ hz.monotone (Fin.le_last s)
  have hint {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      IntervalIntegrable (fun x : ℝ => ‖e x‖^2) volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr (he.mono_set (Ioo_subset_Ioo hu hv))
  have hadd (s : Fin n) : (∫ x in z s.castSucc..z s.succ, ‖e x‖^2) = F (z s.succ) - F (z s.castSucc) := by
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals (hint le_rfl (hleft _) (hright _))
      (hint (hleft _) (hz s.castSucc_lt_succ).le (hright _))
  have hpart : (∑ s : Fin n, ∫ x in z s.castSucc..z s.succ, ‖e x‖^2) = ‖e‖^2 := by
    simp_rw [hadd]
    rw [Finset.sum_sub_distrib, slab_norm_sq_integral hab.le]
    have hzsum := (Fin.sum_univ_succ (fun s => F (z s))).symm.trans
      (Fin.sum_univ_castSucc (fun s => F (z s)))
    rw [h₀, hₙ] at hzsum
    have hFa : F a = 0 := intervalIntegral.integral_same
    change _ = F b
    linarith
  calc
    _ ≤ ∑ s : Fin n, L^2 * ∫ x in z s.castSucc..z s.succ, ‖e x‖^2 := by
      apply Finset.sum_le_sum
      intro s _
      have hs := hz s.castSucc_lt_succ
      apply (heatSlabDataOscillationInternal_subinterval_le j (hleft _) hs (hright _) g).trans
      apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.le) (hL s) 2)
      exact intervalIntegral.integral_nonneg hs.le (fun _ _ => sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hpart]

/-- The actual `m = max 2 (6-k)` equal children of a model slab have at most
`m⁻²` times the parent data oscillation, for the same load derivative. -/
theorem TimePartition.equalChild_dataOscillation_sum_le_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {v : ℕ // 2 ≤ v}) (g : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)))) :
    let z := P.equalChildCut i k
    let hz := P.equalChildCut_strictMono i k
    (∑ s : Fin (temporalSubdivisionCount k), heatSlabDataOscillationInternal (k.val-2)
      (z s.castSucc) (z s.succ) (hz s.castSucc_lt_succ) (heatSubintervalL2RestrictInternal
        (P.equalChildCut_zero i k ▸ hz.monotone (Fin.zero_le s.castSucc))
        (P.equalChildCut_last i k ▸ hz.monotone (Fin.le_last s.succ)) g)) ≤
      heatSlabDataOscillationInternal (k.val-2) _ _ (P.cut_strictMono i.castSucc_lt_succ) g /
        (temporalSubdivisionCount k : ℝ)^2 := by
  intro z hz
  have h := heatSlabDataOscillationInternal_partition_le (k.val-2) (P.cut_strictMono i.castSucc_lt_succ)
    z hz (P.equalChildCut_zero i k) (P.equalChildCut_last i k) (fun s => (P.equalChildCut_succ_sub i k s).le) g
  apply h.trans_eq
  rw [heatSlabDataOscillationInternal_eq, TimePartition.slabLength, div_pow]
  ring

/-- A derivative independently identified on a child produces the same data term
as restriction of the parent derivative at the same physical cut pair. -/
theorem heatSlabDataOscillationInternal_eq_restriction_of_same_load {a b c d c' d' : ℝ} {v : ℝ → E}
    (j : ℕ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hc : c' = c) (hd : d' = d)
    (g : Lp E 2 (volume.restrict (Ioo a b))) (hg : HasSlabLoadDerivativeInternal v a b g)
    (w : Lp E 2 (volume.restrict (Ioo c' d'))) (hw : HasSlabLoadDerivativeInternal v c' d' w) :
    heatSlabDataOscillationInternal j c' d' (by simpa only [hc,hd] using hcd) w =
      heatSlabDataOscillationInternal j c d hcd (heatSubintervalL2RestrictInternal hac hdb g) := by
  subst c'
  subst d'
  obtain ⟨_,_,huniq⟩ := hg.existsUnique_on_subinterval hac hcd hdb
  rw [(huniq _ hw).trans (huniq _ (hg.restrictL2_internal hac hdb)).symm]

/-- Every actual equal-section step has distinct fine-slab indices at the physical
child cuts. Their estimator data terms for the same load satisfy the source factor,
independently of the chosen parent and fine-slab derivative witnesses. -/
theorem TimePartition.actualEqualMSection_dataOscillation_sum_le_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd) (k : {v : ℕ // 2 ≤ v})
    (hstep : P.IsEqualMSectionStep Q k) :
    ∃ (i : Fin P.slabCount) (q : Fin (temporalSubdivisionCount k) ↪ Fin Q.slabCount),
      (∀ s, Q.cut (q s).castSucc = P.equalChildCut i k s.castSucc ∧
        Q.cut (q s).succ = P.equalChildCut i k s.succ) ∧
      ∀ (v : ℝ → E) (g : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)))),
        HasSlabLoadDerivativeInternal v (P.cut i.castSucc) (P.cut i.succ) g →
        ∀ w : (s : Fin (temporalSubdivisionCount k)) →
          Lp E 2 (volume.restrict (Ioo (Q.cut (q s).castSucc) (Q.cut (q s).succ))),
        (∀ s, HasSlabLoadDerivativeInternal v (Q.cut (q s).castSucc) (Q.cut (q s).succ) (w s)) →
        (∑ s, heatSlabDataOscillationInternal (k.val-2) (Q.cut (q s).castSucc) (Q.cut (q s).succ)
          (Q.cut_strictMono (q s).castSucc_lt_succ) (w s)) ≤
          heatSlabDataOscillationInternal (k.val-2) _ _ (P.cut_strictMono i.castSucc_lt_succ) g /
            (temporalSubdivisionCount k : ℝ)^2 := by
  classical
  obtain ⟨i,hi⟩ := P.exists_actualEqualChildSlab Q k hstep
  choose q hleft hright _ _ using hi
  have hq : Function.Injective q := by
    intro s t hst
    apply Fin.castSucc_injective (temporalSubdivisionCount k)
    apply (P.equalChildCut_strictMono i k).injective
    rw [← hleft s, ← hleft t, hst]
  refine ⟨i, ⟨q,hq⟩, fun s => ⟨hleft s,hright s⟩, ?_⟩
  intro v g hg w hw
  apply le_trans _ (P.equalChild_dataOscillation_sum_le_internal i k g)
  apply Finset.sum_le_sum
  intro s _
  apply Eq.le
  exact heatSlabDataOscillationInternal_eq_restriction_of_same_load (k.val-2) _ _ _
    (hleft s) (hright s) g hg (w s) (hw s)

/-- An actual slab retained by another partition has exactly the same data term,
including when the two meshes use independently obtained derivatives of the load. -/
theorem TimePartition.dataOscillation_eq_of_unchanged_slab_internal
    {tEnd : {t : ℝ // 0 < t}} (P Q : TimePartition tEnd) (i : Fin P.slabCount) (q : Fin Q.slabCount)
    (hsame : Q.slab q = P.slab i) (j : ℕ) (v : ℝ → E)
    (g : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))))
    (w : Lp E 2 (volume.restrict (Ioo (Q.cut q.castSucc) (Q.cut q.succ))))
    (hg : HasSlabLoadDerivativeInternal v (P.cut i.castSucc) (P.cut i.succ) g)
    (hw : HasSlabLoadDerivativeInternal v (Q.cut q.castSucc) (Q.cut q.succ) w) :
    heatSlabDataOscillationInternal j _ _ (Q.cut_strictMono q.castSucc_lt_succ) w =
      heatSlabDataOscillationInternal j _ _ (P.cut_strictMono i.castSucc_lt_succ) g := by
  obtain ⟨hc,hd⟩ := (Ioc_eq_Ioc_iff (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hsame
  exact (heatSlabDataOscillationInternal_eq_restriction_of_same_load j le_rfl (P.cut_strictMono i.castSucc_lt_succ)
    le_rfl hc hd g hg w hw).trans (heatSlabDataOscillationInternal_restrict_self j _ g)

end SpaceTimeOptimality.Optimality
