module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadOscillationRefinementInternal
public import SpaceTimeOptimality.Optimality.Temporal.ExactMarkedSectionPartitionInternal

/-! Temporal reduction on the child slabs of a fixed coarse one-dimensional
trial. The continuous coarse time trace supplies the data for each fine Radau interpolation. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (Q : OneDimSpaceTimeMesh domain rootCount tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
  (R : OneDimSpaceTimeMesh domain rootCount tEnd)

/-- Gradient of the actual continuous coarse trial restricted to an arbitrary physical slab. -/
@[expose] noncomputable def oneDimFixedTrialSlabGradientInternal (s : Fin R.time.slabCount) :
    ContinuousMap (R.time.slab s) (SpatialVectorL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let f := oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
  let G := oneDimGradientCLM_internal domain
  exact ⟨fun t => G (f ⟨t.val,oneDimSlab_mem_global_internal R s t⟩),
    G.continuous.comp (f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩

/-- The slab field is the actual physical gradient of the fixed trial minus its
Radau interpolant at the nodes of the testing mesh. -/
@[expose] def OneDimFixedTrialSlabGradientDefectInternal (s : Fin R.time.slabCount)
    (D : Lp (SpatialVectorL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s))) : Prop :=
  let g := oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u R s
  ∀ᵐ t ∂volume.restrict (R.time.slab s), ∀ ht : t ∈ R.time.slab s,
    D t = g ⟨t,ht⟩ - (R.time.rightRadauInterpolation s (k.val-2) _ g).val ⟨t,ht⟩

theorem oneDimFixedTrialSlabGradientDefect_unique_internal (s : Fin R.time.slabCount)
    {D D' : Lp (SpatialVectorL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (R.time.slab s))}
    (h : OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u R s D)
    (h' : OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u R s D') : D = D' := by
  apply Lp.ext
  filter_upwards [h,h',ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := R.time.cut s.castSucc)
    (b := R.time.cut s.succ))] with t ht ht' hmem
  exact (ht hmem).trans (ht' hmem).symm

/-- On the trial's own mesh this is exactly the estimator's gradient defect. -/
theorem oneDimFixedTrialSlabGradientDefect_self_iff_internal (i : Fin Q.time.slabCount)
    (D : Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Q.time.slab i))) :
    OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u Q i D ↔
      OneDimTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u i D := Iff.rfl

/-- A single physical gradient polynomial describes the fixed trial defect on
both its coarse slab and every actual slab contained in it. -/
theorem oneDimFixedTrialSlabGradientPolynomial_exists_internal (i : Fin Q.time.slabCount) :
    ∃ W : PolynomialModule ℝ (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain),
      (∀ n, k.val < n → W.coeff n = 0) ∧
      ∀ (S : OneDimSpaceTimeMesh domain rootCount tEnd) (s : Fin S.time.slabCount),
        S.time.slab s ⊆ Q.time.slab i →
        OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd Q p k u S s
          (S.time.radauPolynomialDefectLpInternal s (k.val-2) W) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let G := oneDimGradientCLM_internal domain
  obtain ⟨U,hU,_,hrep,_⟩ := oneDimRadauSlab_gradientInterpolation_polynomial_internal domain rootCount tEnd Q p k u i
  let W := PolynomialModule.map ℝ G.toLinearMap U
  have hW (n : ℕ) (hn : k.val < n) : W.coeff n = 0 := by
    change G (U.coeff n) = 0
    rw [hU n hn, map_zero]
  refine ⟨W,hW,?_⟩
  intro S s hsub
  let grad := oneDimFixedTrialSlabGradientInternal domain rootCount tEnd Q p k u S s
  have hfun : S.time.radauDefectInputInternal s W = grad := by
    ext t : 1
    change PolynomialModule.eval t.val (PolynomialModule.map ℝ G.toLinearMap U) = G _
    exact (PolynomialModule.eval_map ℝ G.toLinearMap U t.val).trans
      (congrArg G (hrep ⟨t.val,hsub t.property⟩).symm)
  have hk := Nat.sub_add_cancel k.property
  filter_upwards [S.time.radauPolynomialDefectLpInternal_ae s (k.val-2) W (fun n hn => hW n (hk ▸ hn))] with t ht
  intro hm
  change _ = grad ⟨t,hm⟩ - (S.time.rightRadauInterpolation s (k.val-2) _ grad).val ⟨t,hm⟩
  rw [← hfun]
  exact ht hm

private theorem radauDefect_sum_le_at_child_cuts {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : {t : ℝ // 0 < t}} (P S : TimePartition T) (i : Fin P.slabCount) (k : {q : ℕ // 2 ≤ q})
    (q : Fin (temporalSubdivisionCount k) ↪ Fin S.slabCount)
    (hcut : ∀ s, S.cut (q s).castSucc = P.equalChildCut i k s.castSucc ∧
      S.cut (q s).succ = P.equalChildCut i k s.succ) (W : PolynomialModule ℝ F) :
    (∑ s, ‖S.radauPolynomialDefectLpInternal (q s) (k.val-2) W‖^2) ≤
      ‖P.radauPolynomialDefectLpInternal i (k.val-2) W‖^2 / (temporalSubdivisionCount k : ℝ)^2 := by
  have hlen (s : Fin (temporalSubdivisionCount k)) : S.slabLength (q s) = P.slabLength i / temporalSubdivisionCount k := by
    rw [TimePartition.slabLength, (hcut s).1, (hcut s).2, P.equalChildCut_succ_sub]
  have hm : (0 : ℝ) < temporalSubdivisionCount k := by exact_mod_cast temporalSubdivisionCount_pos k
  have h1 : (1 : ℝ) ≤ temporalSubdivisionCount k := by exact_mod_cast temporalSubdivisionCount_pos k
  have hk := Nat.sub_add_cancel k.property
  calc
    _ = ‖P.radauPolynomialDefectLpInternal i (k.val-2) W‖^2 / (temporalSubdivisionCount k : ℝ)^(2*k.val) := by
      simp_rw [TimePartition.radauPolynomialDefectLpInternal_norm_sq, hlen, hk]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, pow_succ (temporalSubdivisionCount k : ℝ)]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm _) (pow_le_pow_right₀ h1 (by omega))

/-- Both physical endpoints identify the children of a selected coarse slab. On those
indices the fixed coarse trial and the same load satisfy squared temporal reduction. -/
theorem oneDimRadauModelTimeIndicatorSq_fixedTrial_at_child_cuts_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load)
    (i : Fin M.val.time.slabCount) (q : Fin (temporalSubdivisionCount k) ↪ Fin R.time.slabCount)
    (hcut : ∀ s, R.time.cut (q s).castSucc = M.val.time.equalChildCut i k s.castSucc ∧
      R.time.cut (q s).succ = M.val.time.equalChildCut i k s.succ) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let coarse := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
      ∃ (D : (s : Fin (temporalSubdivisionCount k)) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
          2 (volume.restrict (R.time.slab (q s))))
        (w : (s : Fin (temporalSubdivisionCount k)) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
          2 (volume.restrict (Ioo (R.time.cut (q s).castSucc) (R.time.cut (q s).succ)))),
        (∀ s, OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k coarse R (q s) (D s) ∧
          HasSlabLoadDerivativeInternal v (R.time.cut (q s).castSucc) (R.time.cut (q s).succ) (w s)) ∧
        (∑ s, (‖D s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (R.time.cut_strictMono (q s).castSucc_lt_succ) (w s))) ≤
          (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload i).val /
            (temporalSubdivisionCount k : ℝ)^2 := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro v coarse
  obtain ⟨d,g,hd,hg,he⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain rootCount tEnd p k
    Cgrad CrCFL Q₀ hQ₀ M load u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain rootCount tEnd Q₀ load).mpr hload) i).choose_spec.1
  obtain ⟨W,_,hW⟩ := oneDimFixedTrialSlabGradientPolynomial_exists_internal domain rootCount tEnd M.val p k coarse i
  have hparent : M.val.time.radauPolynomialDefectLpInternal i (k.val-2) W = d :=
    oneDimFixedTrialSlabGradientDefect_unique_internal domain rootCount tEnd M.val p k coarse M.val i
      (hW _ _ Subset.rfl) ((oneDimFixedTrialSlabGradientDefect_self_iff_internal domain rootCount tEnd M.val p k coarse i d).mpr hd)
  have hlo (s) : M.val.time.cut i.castSucc ≤ R.time.cut (q s).castSucc := by
    rw [(hcut s).1, ← M.val.time.equalChildCut_zero i k]
    exact (M.val.time.equalChildCut_strictMono i k).monotone (Fin.zero_le _)
  have hhi (s) : R.time.cut (q s).succ ≤ M.val.time.cut i.succ := by
    rw [(hcut s).2, ← M.val.time.equalChildCut_last i k]
    exact (M.val.time.equalChildCut_strictMono i k).monotone (Fin.le_last _)
  have hder (s : Fin (temporalSubdivisionCount k)) :=
    HasSlabLoadDerivativeInternal.existsUnique_on_subinterval (v := v) (g := g) hg (hlo s)
      (R.time.cut_strictMono (q s).castSucc_lt_succ) (hhi s)
  choose w hw _ using hder
  let D := fun s => R.time.radauPolynomialDefectLpInternal (q s) (k.val-2) W
  have hfield (s) : OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k coarse R (q s) (D s) :=
    hW R (q s) (Ioc_subset_Ioc (hlo s) (hhi s))
  refine Exists.intro D ?_
  refine Exists.intro w ?_
  refine And.intro (fun s => And.intro (hfield s) (hw s)) ?_
  have hrad := radauDefect_sum_le_at_child_cuts M.val.time R.time i k q hcut W
  rw [hparent] at hrad
  rw [Finset.sum_add_distrib]
  have hosc := M.val.time.equalChild_dataOscillation_sum_le_internal i k g
  have htransfer : (∑ s, heatSlabDataOscillationInternal (k.val-2) _ _
      (R.time.cut_strictMono (q s).castSucc_lt_succ) (w s)) ≤
      heatSlabDataOscillationInternal (k.val-2) _ _ (M.val.time.cut_strictMono i.castSucc_lt_succ) g /
        (temporalSubdivisionCount k : ℝ)^2 := by
    apply le_trans _ hosc
    apply Finset.sum_le_sum
    intro s _
    exact (heatSlabDataOscillationInternal_eq_restriction_of_same_load (k.val-2) _ _ _
      (hcut s).1 (hcut s).2 g hg (w s) (hw s)).le
  apply (add_le_add hrad htransfer).trans_eq
  exact (add_div _ _ _).symm.trans (congrArg (fun z : ℝ => z / (temporalSubdivisionCount k : ℝ)^2) he.symm)

/-- The selected coarse solution, held fixed while computing the fine Radau
interpolants, satisfies local squared temporal reduction at every actual equal
section. The fine gradient and load fields realize their defining physical tests. -/
theorem oneDimRadauModelTimeIndicatorSq_fixedTrial_equalSection_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (hstep : M.val.time.IsEqualMSectionStep R.time k)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let coarse := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    ∃ (i : Fin M.val.time.slabCount) (q : Fin (temporalSubdivisionCount k) ↪ Fin R.time.slabCount),
      (∀ s, R.time.cut (q s).castSucc = M.val.time.equalChildCut i k s.castSucc ∧
        R.time.cut (q s).succ = M.val.time.equalChildCut i k s.succ) ∧
      ∃ (D : (s : Fin (temporalSubdivisionCount k)) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
          2 (volume.restrict (R.time.slab (q s))))
        (w : (s : Fin (temporalSubdivisionCount k)) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
          2 (volume.restrict (Ioo (R.time.cut (q s).castSucc) (R.time.cut (q s).succ)))),
        (∀ s, OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k coarse R (q s) (D s) ∧
          HasSlabLoadDerivativeInternal v (R.time.cut (q s).castSucc) (R.time.cut (q s).succ) (w s)) ∧
        (∑ s, (‖D s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (R.time.cut_strictMono (q s).castSucc_lt_succ) (w s))) ≤
          (oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload i).val /
            (temporalSubdivisionCount k : ℝ)^2 := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro v coarse
  obtain ⟨i,hi⟩ := M.val.time.exists_actualEqualChildSlab R.time k hstep
  choose q hleft hright _ _ using hi
  have hq : Function.Injective q := by
    intro s t hst
    apply Fin.castSucc_injective (temporalSubdivisionCount k)
    apply (M.val.time.equalChildCut_strictMono i k).injective
    rw [← hleft s, ← hleft t, hst]
  let e : Fin (temporalSubdivisionCount k) ↪ Fin R.time.slabCount := ⟨q,hq⟩
  have hcut (s) : R.time.cut (e s).castSucc = M.val.time.equalChildCut i k s.castSucc ∧
      R.time.cut (e s).succ = M.val.time.equalChildCut i k s.succ := ⟨hleft s,hright s⟩
  exact ⟨i,e,hcut, oneDimRadauModelTimeIndicatorSq_fixedTrial_at_child_cuts_internal domain rootCount tEnd
    p k R Cgrad CrCFL Q₀ hQ₀ M load u₀ hload i e hcut⟩

/-- Marked coarse intervals and their child indices enumerate exactly the new
physical slabs. Each pair is counted once, including at shared time endpoints. -/
theorem TimePartition.markedSection_newSlab_embedding_internal
    {T : {t : ℝ // 0 < t}} (P S : TimePartition T) (k : {v : ℕ // 2 ≤ v})
    (A : Finset (Fin P.slabCount)) (hA : P.IsMarkedSectionPartitionInternal k A S) :
    ∃ e : ({i : Fin P.slabCount // i ∈ A} × Fin (temporalSubdivisionCount k)) ↪ Fin S.slabCount,
      (∀ x, S.cut (e x).castSucc = P.equalChildCut x.1.val k x.2.castSucc ∧
        S.cut (e x).succ = P.equalChildCut x.1.val k x.2.succ) ∧
      ∀ s, s ∈ Set.range e ↔ ∀ i, S.slab s ≠ P.slab i := by
  classical
  let J := {i : Fin P.slabCount // i ∈ A} × Fin (temporalSubdivisionCount k)
  have hexc (x : J) := hA.1 x.1.val x.1.property x.2
  choose f hf using hexc
  have hcut (x : J) : S.cut (f x).castSucc = P.equalChildCut x.1.val k x.2.castSucc ∧
      S.cut (f x).succ = P.equalChildCut x.1.val k x.2.succ :=
    (Ioc_eq_Ioc_iff (Or.inl (S.cut_strictMono (f x).castSucc_lt_succ))).mp (hf x)
  have hsub (x : J) : S.slab (f x) ⊆ P.slab x.1.val := by
    apply Ioc_subset_Ioc
    · rw [(hcut x).1, ← P.equalChildCut_zero x.1.val k]
      exact (P.equalChildCut_strictMono _ _).monotone (Fin.zero_le _)
    · rw [(hcut x).2, ← P.equalChildCut_last x.1.val k]
      exact (P.equalChildCut_strictMono _ _).monotone (Fin.le_last _)
  have hpid {a b : Fin P.slabCount} {t : ℝ} (ha : t ∈ P.slab a) (hb : t ∈ P.slab b) : a = b := by
    by_contra hne
    exact (P.slabs_disjoint a b hne).le_bot ⟨ha,hb⟩
  have hfid {a b : Fin S.slabCount} {t : ℝ} (ha : t ∈ S.slab a) (hb : t ∈ S.slab b) : a = b := by
    by_contra hne
    exact (S.slabs_disjoint a b hne).le_bot ⟨ha,hb⟩
  have hinj : Function.Injective f := by
    intro x y he
    obtain ⟨t,ht⟩ := S.slab_nonempty (f x)
    have hpar := hpid (hsub x ht) (hsub y (he ▸ ht))
    apply Prod.ext (Subtype.ext hpar)
    apply Fin.castSucc_injective (temporalSubdivisionCount k)
    apply (P.equalChildCut_strictMono y.1.val k).injective
    rw [← hpar, ← (hcut x).1, he, hpar, (hcut y).1]
  refine ⟨⟨f,hinj⟩,hcut,?_⟩
  intro s
  constructor
  · rintro ⟨x,rfl⟩ i heq
    obtain ⟨t,ht⟩ := S.slab_nonempty (f x)
    have hpar := hpid (hsub x ht) (heq ▸ ht)
    have hends := (Ioc_eq_Ioc_iff (Or.inl (S.cut_strictMono (f x).castSucc_lt_succ))).mp heq
    have hlen : S.slabLength (f x) = P.slabLength x.1.val / temporalSubdivisionCount k := by
      rw [TimePartition.slabLength, (hcut x).1, (hcut x).2, P.equalChildCut_succ_sub]
    have hsame : S.slabLength (f x) = P.slabLength x.1.val := by
      rw [hpar, TimePartition.slabLength, hends.1, hends.2, TimePartition.slabLength]
    have hm : (1 : ℝ) < temporalSubdivisionCount k := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 (6 - k.val)))
    exact (ne_of_lt (div_lt_self (P.slabLength_pos _) hm)) (hlen.symm.trans hsame)
  · intro hnew
    obtain ⟨t,ht⟩ := S.slab_nonempty s
    have hglobal : t ∈ ⋃ i, P.slab i := by
      rw [P.iUnion_slab_eq_Ioc, ← S.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨s,ht⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hglobal
    by_cases ha : i ∈ A
    · obtain ⟨j,hj⟩ := P.mem_equalChildSlab_of_mem_parent i k hi
      let x : J := (⟨i,ha⟩,j)
      exact ⟨x, hfid ((hf x).symm ▸ hj) ht⟩
    · obtain ⟨u,hu⟩ := hA.2 i ha
      exact False.elim (hnew i ((hfid (hu.symm ▸ hi) ht) ▸ hu))

/-- For simultaneous subdivision of all closed temporal marks, the fixed coarse
solution's indicators on precisely the new time slabs have collective norm at
most `1/m` times the norm on the marked original slabs. -/
theorem oneDimRadauModelTimeIndicatorSq_fixedTrial_markedSection_internal
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
    (M : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (A : Finset (Fin M.val.time.slabCount)) (hA : M.val.time.IsMarkedSectionPartitionInternal k A R.time)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let v := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let coarse := oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let η := oneDimRadauModelTimeIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    ∃ (e : ({i : Fin M.val.time.slabCount // i ∈ A} × Fin (temporalSubdivisionCount k)) ↪ Fin R.time.slabCount)
      (mass : ({i : Fin M.val.time.slabCount // i ∈ A} × Fin (temporalSubdivisionCount k)) → ℝ),
      (∀ s, s ∈ Set.range e ↔ ∀ i, R.time.slab s ≠ M.val.time.slab i) ∧
      (∀ x, R.time.slab (e x) = M.val.time.equalChildSlab x.1.val k x.2 ∧ ∃ D w,
        OneDimFixedTrialSlabGradientDefectInternal domain rootCount tEnd M.val p k coarse R (e x) D ∧
        HasSlabLoadDerivativeInternal v (R.time.cut (e x).castSucc) (R.time.cut (e x).succ) w ∧
        mass x = ‖D‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
          (R.time.cut_strictMono (e x).castSucc_lt_succ) w) ∧
      (∑ x, mass x) ≤ (∑ i : {i : Fin M.val.time.slabCount // i ∈ A}, (η i.val).val) /
        (temporalSubdivisionCount k : ℝ)^2 ∧
      Real.sqrt (∑ x, mass x) ≤ Real.sqrt (∑ i : {i : Fin M.val.time.slabCount // i ∈ A}, (η i.val).val) /
        temporalSubdivisionCount k := by
  classical
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro v coarse η
  let J := {i : Fin M.val.time.slabCount // i ∈ A}
  let K := Fin (temporalSubdivisionCount k)
  obtain ⟨e,hends,hnew⟩ := M.val.time.markedSection_newSlab_embedding_internal R.time k A hA
  let q (i : J) : K ↪ Fin R.time.slabCount :=
    ⟨fun s => e (i,s), fun s t h => congrArg Prod.snd (e.injective h)⟩
  have hlocal (i : J) := oneDimRadauModelTimeIndicatorSq_fixedTrial_at_child_cuts_internal
    domain rootCount tEnd p k R Cgrad CrCFL Q₀ hQ₀ M load u₀ hload i.val (q i) (fun s => hends (i,s))
  choose D w hfield hle using hlocal
  let mass (x : J × K) : ℝ := ‖D x.1 x.2‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (R.time.cut_strictMono (e x).castSucc_lt_succ) (w x.1 x.2)
  have htotal : (∑ x, mass x) ≤ (∑ i : J, (η i.val).val) / (temporalSubdivisionCount k : ℝ)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => hle i)
  refine ⟨e,mass,hnew,?_,htotal,?_⟩
  · intro x
    have hslab : R.time.slab (e x) = M.val.time.equalChildSlab x.1.val k x.2 :=
      (Ioc_eq_Ioc_iff (Or.inl (R.time.cut_strictMono (e x).castSucc_lt_succ))).mpr (hends x)
    exact ⟨hslab,D x.1 x.2,w x.1 x.2,(hfield x.1 x.2).1,(hfield x.1 x.2).2,rfl⟩
  · have h := Real.sqrt_le_sqrt htotal
    rw [Real.sqrt_div (Finset.sum_nonneg (fun i _ => (η i.val).property)), Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact h

end SpaceTimeOptimality.Optimality
