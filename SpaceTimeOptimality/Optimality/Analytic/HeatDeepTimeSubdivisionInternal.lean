module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeightedPhysicalSlabsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadOscillationRefinementInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal

/-! A proper temporal descendant is at most a first child's length from its
old slab. The load and Radau estimates sum over arbitrary disjoint descendants. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

private theorem length_mono (P S : TimePartition T) (i : Fin P.slabCount) (q : Fin S.slabCount)
    (hs : S.slab q ⊆ P.slab i) : S.slabLength q ≤ P.slabLength i := by
  have he := (Ioc_subset_Ioc_iff (S.cut_strictMono q.castSucc_lt_succ)).mp hs
  exact sub_le_sub he.1 he.2

/-- Every leaf after arbitrary many time subdivisions is either its original
parent slab or has length at most one m-th of that parent's length. -/
theorem TimePartition.equalMSectionRefinement_parentLength_internal (P U : TimePartition T)
    (k : {q : ℕ // 2≤q}) (h : P.IsEqualMSectionRefinement k U) :
    ∀ q : Fin U.slabCount, ∃ i : Fin P.slabCount, U.slab q ⊆ P.slab i ∧
      (U.slab q = P.slab i ∨ U.slabLength q ≤ P.slabLength i / temporalSubdivisionCount k) := by
  change Relation.ReflTransGen (fun A B : TimePartition T => A.IsEqualMSectionStep B k) P U at h
  induction h with
  | refl => exact fun q => ⟨q,Subset.rfl,Or.inl rfl⟩
  | @tail S R _ hs ih =>
    obtain ⟨split,_,hc⟩ := S.classify_actualEqualMSectionSlab R k hs
    intro q
    rcases hc q with ⟨b,hb⟩ | ⟨s,_,hslab⟩
    · obtain ⟨i,hi,_⟩ := ih split
      have hends := (Ioc_eq_Ioc_iff (Or.inl (R.cut_strictMono q.castSucc_lt_succ))).mp hb
      refine ⟨i,?_,Or.inr ?_⟩
      · exact (hb ▸ S.equalChildSlab_subset_parent k split b).trans hi
      · rw [TimePartition.slabLength,hends.1,hends.2,S.equalChildCut_succ_sub]
        exact div_le_div_of_nonneg_right (length_mono P S i split hi) (Nat.cast_nonneg _)
    · obtain ⟨i,hi,he⟩ := ih s
      have hends := (Ioc_eq_Ioc_iff (Or.inl (R.cut_strictMono q.castSucc_lt_succ))).mp hslab
      have hlen : R.slabLength q = S.slabLength s := by
        rw [TimePartition.slabLength,TimePartition.slabLength,hends.1,hends.2]
      exact ⟨i,hslab ▸ hi,he.imp (fun e => hslab.trans e) (fun e => hlen.trans_le e)⟩

private theorem length_sum_le (P U : TimePartition T) (i : Fin P.slabCount) (S : Finset (Fin U.slabCount))
    (h : ∀ q : S, U.slab q.val ⊆ P.slab i) : (∑ q : S, U.slabLength q.val) ≤ P.slabLength i := by
  classical
  have hl (A : TimePartition T) (j : Fin A.slabCount) : A.slabLength j = ∫ _ in A.slab j, (1:ℝ) := by
    change A.slabLength j = ∫ _ in Ioc (A.cut j.castSucc) (A.cut j.succ), (1:ℝ)
    rw [← intervalIntegral.integral_of_le (A.cut_strictMono j.castSucc_lt_succ).le,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    rfl
  have hi (A : TimePartition T) (j : Fin A.slabCount) : IntegrableOn (fun _ : ℝ => (1:ℝ)) (A.slab j) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hd : Pairwise (fun a b : S => Disjoint (U.slab a.val) (U.slab b.val)) :=
    fun _ _ hn => U.slabs_disjoint _ _ (fun e => hn (Subtype.ext e))
  simp_rw [hl]
  rw [← integral_iUnion_fintype (s := fun q : S => U.slab q.val) (fun _ => measurableSet_Ioc) hd (fun q => hi U q.val)]
  exact setIntegral_mono_set (hi P i) (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall (iUnion_subset h))

/-- Fixed-polynomial defect energy summed over any selected actual descendants
with the one-child length bound, including descendants several levels deeper. -/
theorem TimePartition.radauDefect_deep_sum_le_pow_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P U : TimePartition T)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount)) (hI : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (k : {q : ℕ // 2≤q}) (hlen : ∀ q : S, U.slabLength q.val ≤ P.slabLength i / temporalSubdivisionCount k)
    (W : PolynomialModule ℝ E) :
    (∑ q : S, ‖U.radauPolynomialDefectLpInternal q.val (k.val-2) W‖^2) ≤
      ‖P.radauPolynomialDefectLpInternal i (k.val-2) W‖^2/(temporalSubdivisionCount k : ℝ)^(2*k.val) := by
  let m : ℝ := temporalSubdivisionCount k
  let l := P.slabLength i
  let c := heatRadauDefectUnitEnergyInternal (k.val-2)*‖W.coeff k.val‖^2
  have hm : 0<m := by dsimp [m]; exact_mod_cast temporalSubdivisionCount_pos k
  have hc : 0 ≤ c := mul_nonneg (heatRadauDefectUnitEnergyInternal_pos _).le (sq_nonneg _)
  have he (A : TimePartition T) (j : Fin A.slabCount) :
      ‖A.radauPolynomialDefectLpInternal j (k.val-2) W‖^2 = c*((A.slabLength j)^(2*k.val)*(A.slabLength j)) := by
    rw [TimePartition.radauPolynomialDefectLpInternal_norm_sq,Nat.sub_add_cancel k.property,pow_succ]
    dsimp [c]
    ring
  simp_rw [he]
  have hloc (q : S) : (U.slabLength q.val)^(2*k.val)*(U.slabLength q.val) ≤
      (l/m)^(2*k.val)*(U.slabLength q.val) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (U.slabLength_pos q.val).le (hlen q) _) (U.slabLength_pos q.val).le
  have hs := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset S)) => hloc q)
  rw [← Finset.mul_sum] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (length_sum_le P U i S hI)
    (pow_nonneg (div_nonneg (P.slabLength_pos i).le hm.le) _))
  rw [← Finset.mul_sum]
  calc
    _ ≤ c*((l/m)^(2*k.val)*l) := mul_le_mul_of_nonneg_left hs' hc
    _ = c*(l^(2*k.val)*l)/m^(2*k.val) := by rw [div_pow]; ring

/-- The degree-independent squared contraction factor used together with the load oscillation. -/
theorem TimePartition.radauDefect_deep_sum_le_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P U : TimePartition T)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount)) (hI : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (k : {q : ℕ // 2≤q}) (hlen : ∀ q : S, U.slabLength q.val ≤ P.slabLength i / temporalSubdivisionCount k)
    (W : PolynomialModule ℝ E) :
    (∑ q : S, ‖U.radauPolynomialDefectLpInternal q.val (k.val-2) W‖^2) ≤
      ‖P.radauPolynomialDefectLpInternal i (k.val-2) W‖^2/(temporalSubdivisionCount k : ℝ)^2 := by
  have hm : (1:ℝ) ≤ temporalSubdivisionCount k := by exact_mod_cast (show 1 ≤ temporalSubdivisionCount k from temporalSubdivisionCount_pos k)
  apply (P.radauDefect_deep_sum_le_pow_internal U i S hI k hlen W).trans
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (lt_of_lt_of_le zero_lt_one hm) _)
    (pow_le_pow_right₀ hm (by omega))

private theorem restrictions_integral_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P U : TimePartition T) (i : Fin P.slabCount) (S : Finset (Fin U.slabCount)) (hI : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (F : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)))) :
    (∑ q : S, ∫ t in U.cut q.val.castSucc..U.cut q.val.succ, ‖F t‖^2) ≤ ‖F‖^2 := by
  let ends (q : S) := (Ioc_subset_Ioc_iff (U.cut_strictMono q.val.castSucc_lt_succ)).mp (hI q)
  have hm : MemLp (fun t => F t) 2 (volume.restrict (P.slab i)) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
    exact Lp.memLp F
  let G := hm.toLp (fun t => F t)
  have hG : ⇑G =ᵐ[volume.restrict (P.slab i)] F := hm.coeFn_toLp
  have hnorm {a b : ℝ} (V : Lp E 2 (volume.restrict (Ioc a b))) :
      ‖V‖^2 = ∫ t in Ioc a b, ‖V t‖^2 := by
    rw [← real_inner_self_eq_norm_sq V,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hparent : ‖G‖^2 = ‖F‖^2 := by
    calc
      ‖G‖^2 = ∫ t in P.slab i, ‖G t‖^2 := hnorm G
      _ = ∫ t in P.slab i, ‖F t‖^2 :=
        integral_congr_ae (hG.mono fun t ht => congrArg (fun x : E => ‖x‖^2) ht)
      _ = ∫ t in Ioo (P.cut i.castSucc) (P.cut i.succ), ‖F t‖^2 :=
        congrArg (fun μ : Measure ℝ => ∫ t, ‖F t‖^2 ∂μ) (heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i).symm
      _ = ‖F‖^2 := by rw [← real_inner_self_eq_norm_sq F,L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  have hloc (q : S) : ‖heatIocL2RestrictionInternal (ends q).2 (ends q).1 G‖^2 =
      ∫ t in U.cut q.val.castSucc..U.cut q.val.succ, ‖F t‖^2 := by
    rw [hnorm,intervalIntegral.integral_of_le (U.cut_strictMono q.val.castSucc_lt_succ).le]
    have hres := heatIocL2RestrictionInternal_ae (ends q).2 (ends q).1 G
    exact integral_congr_ae ((hres.trans (hG.filter_mono (ae_mono (Measure.restrict_mono_set volume (hI q))))).mono
      (fun t ht => congrArg (fun x : E => ‖x‖^2) ht))
  have h := P.restriction_sq_sum_le_internal U i S hI G
  change (∑ q : S, ‖heatIocL2RestrictionInternal (ends q).2 (ends q).1 G‖^2) ≤ ‖G‖^2 at h
  simpa only [hloc,hparent] using h

/-- Squared data oscillations contract by 1/m² on any collection of deep
descendants of one removed parent, for the very same physical load. -/
theorem TimePartition.dataOscillation_deep_sum_le_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (P U : TimePartition T)
    (i : Fin P.slabCount) (S : Finset (Fin U.slabCount)) (hI : ∀ q : S, U.slab q.val ⊆ P.slab i)
    (k : {q : ℕ // 2≤q}) (hlen : ∀ q : S, U.slabLength q.val ≤ P.slabLength i / temporalSubdivisionCount k)
    {v : ℝ → E} (g : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))))
    (hg : HasSlabLoadDerivativeInternal v (P.cut i.castSucc) (P.cut i.succ) g)
    (w : (q : S) → Lp E 2 (volume.restrict (Ioo (U.cut q.val.castSucc) (U.cut q.val.succ))))
    (hw : ∀ q : S, HasSlabLoadDerivativeInternal v (U.cut q.val.castSucc) (U.cut q.val.succ) (w q)) :
    (∑ q : S, heatSlabDataOscillationInternal (k.val-2) _ _ (U.cut_strictMono q.val.castSucc_lt_succ) (w q)) ≤
      heatSlabDataOscillationInternal (k.val-2) _ _ (P.cut_strictMono i.castSucc_lt_succ) g / (temporalSubdivisionCount k : ℝ)^2 := by
  let j := k.val-2
  let L := P.slabLength i/(temporalSubdivisionCount k:ℝ)
  let F := g-heatHilbertSlabPolynomialProjection_internal j _ _ (P.cut_strictMono i.castSucc_lt_succ) g
  have hloc (q : S) :
      heatSlabDataOscillationInternal j _ _ (U.cut_strictMono q.val.castSucc_lt_succ) (w q) ≤
      L^2*(∫ t in U.cut q.val.castSucc..U.cut q.val.succ, ‖F t‖^2) := by
    have hc := (Ioc_subset_Ioc_iff (U.cut_strictMono q.val.castSucc_lt_succ)).mp (hI q)
    rw [heatSlabDataOscillationInternal_eq_restriction_of_same_load j hc.2 (U.cut_strictMono q.val.castSucc_lt_succ) hc.1
      rfl rfl g hg (w q) (hw q)]
    apply (heatSlabDataOscillationInternal_subinterval_le j hc.2 _ hc.1 g).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (U.slabLength_pos q.val).le (hlen q) 2)
      (intervalIntegral.integral_nonneg (U.cut_strictMono q.val.castSucc_lt_succ).le (fun _ _ => sq_nonneg _))
  apply (Finset.sum_le_sum (fun q _ => hloc q)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (restrictions_integral_sq_le P U i S hI F) (sq_nonneg L)).trans_eq
  rw [heatSlabDataOscillationInternal_eq]
  dsimp [L,TimePartition.slabLength,F,j]
  rw [div_pow]
  ring

end SpaceTimeOptimality.Optimality
