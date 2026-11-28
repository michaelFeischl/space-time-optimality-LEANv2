module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimTemporalIndicatorPerturbationInternal

/-! Temporal stability and marked-slab reduction for the two selected Radau
solutions on actual one-dimensional space-time refinements. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0 < t}}

/-- Indices of the physical slabs of P absent from S, detected by equality
of the entire half-open interval. -/
@[expose] noncomputable def TimePartition.slabDifferenceInternal (P S : TimePartition T) :
    Finset (Fin P.slabCount) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, P.slab i ≠ S.slab j)

/-- Indices of the physical slabs of P which also belong to S. -/
@[expose] noncomputable def TimePartition.slabIntersectionInternal (P S : TimePartition T) :
    Finset (Fin P.slabCount) := by
  classical
  exact Finset.univ.filter (fun i => ∃ j, P.slab i = S.slab j)

/-- The physically removed coarse slabs are exactly the closed marks, and their
union is exactly the union of the newly created fine slabs. -/
theorem TimePartition.markedSection_difference_union_internal (P S : TimePartition T)
    (k : {q : ℕ // 2 ≤ q}) (A : Finset (Fin P.slabCount)) (hA : P.IsMarkedSectionPartitionInternal k A S) :
    P.slabDifferenceInternal S = A ∧
      (⋃ q : S.slabDifferenceInternal P, S.slab q.val) = ⋃ i : A, P.slab i.val := by
  classical
  let J := A × Fin (temporalSubdivisionCount k)
  obtain ⟨e,hcut,hnew⟩ := P.markedSection_newSlab_embedding_internal S k A hA
  have heq (x : J) : S.slab (e x) = P.equalChildSlab x.1.val k x.2 :=
    (Ioc_eq_Ioc_iff (Or.inl (S.cut_strictMono (e x).castSucc_lt_succ))).mpr (hcut x)
  have memdiff (P S : TimePartition T) (i) : i ∈ P.slabDifferenceInternal S ↔ ∀ j, P.slab i ≠ S.slab j := by
    simp only [TimePartition.slabDifferenceInternal,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · ext i
    rw [memdiff]
    constructor
    · intro h
      by_contra hi
      obtain ⟨q,hq⟩ := hA.2 i hi
      exact h q hq.symm
    · intro hi q hq
      let x : J := (⟨i,hi⟩,⟨0,temporalSubdivisionCount_pos k⟩)
      have hsub : S.slab (e x) ⊆ P.slab i := heq x ▸ P.equalChildSlab_subset_parent k _ _
      obtain ⟨t,ht⟩ := S.slab_nonempty (e x)
      have hid : e x = q := by
        by_contra hne
        exact (S.slabs_disjoint _ _ hne).le_bot ⟨ht,hq ▸ hsub ht⟩
      exact ((hnew _).mp ⟨x,rfl⟩ i) ((congrArg S.slab hid).trans hq.symm)
  · ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q,hq⟩
      obtain ⟨x,hx⟩ := (hnew q.val).mpr ((memdiff S P _).mp q.property)
      exact ⟨x.1,P.equalChildSlab_subset_parent k _ _ ((heq x) ▸ (hx ▸ hq : t ∈ S.slab (e x)))⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := P.mem_equalChildSlab_of_mem_parent i.val k hi
      let x : J := (i,j)
      exact ⟨⟨e x,(memdiff S P _).mpr ((hnew _).mp ⟨x,rfl⟩)⟩,(heq x).symm ▸ hj⟩

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (M N : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd Q₀ load)

/-- A2 for one simultaneous marked section. B consists of exactly the
genuinely new fine time slabs, and A is the set of closed split marks. -/
private theorem temporalReductionMarkedOfBound
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C)
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) ≤ Real.sqrt (∑ i : A, (η i.val).val) / temporalSubdivisionCount k +
      C * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro B η η' u v
  let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
  obtain ⟨d,w,hfield,hpert⟩ := oneDimRadauModelTimeIndicator_perturbationOnPatch_of_bound_internal domain roots tEnd p k
    Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload hC href B
  obtain ⟨e,mass,hnew,hmass,_,hred⟩ := oneDimRadauModelTimeIndicatorSq_fixedTrial_markedSection_internal
    domain roots tEnd p k N.val Cgrad CrCFL Q₀ hQ₀ M A hA load u₀ hload
  let J := A × Fin (temporalSubdivisionCount k)
  have hmem (s) : s ∈ B ↔ ∀ i, N.val.time.slab s ≠ M.val.time.slab i := by
    simp only [B,TimePartition.slabDifferenceInternal,Finset.mem_filter,Finset.mem_univ,true_and]
  let b (x : J) : B := ⟨e x,(hmem (e x)).mpr ((hnew _).mp ⟨x,rfl⟩)⟩
  have hbij : Function.Bijective b := by
    constructor
    · intro x y h
      exact e.injective (congrArg Subtype.val h)
    · intro s
      obtain ⟨x,hx⟩ := (hnew s.val).mpr ((hmem s.val).mp s.property)
      exact ⟨x,Subtype.ext hx⟩
  let equiv := Equiv.ofBijective b hbij
  let localMass (s : B) := ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (N.val.time.cut_strictMono s.val.castSucc_lt_succ) (w s)
  have hmatch (x : J) : localMass (equiv x) = mass x := by
    obtain ⟨_,D,g,hD,hg,he⟩ := hmass x
    have h1 := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u N.val (e x)
      (hfield (b x)).1 hD
    have h2 := (oneDimLoadDerivative_existsUnique_on_reachable_slab domain roots tEnd k Q₀ N.val N.property.1 load
      ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd Q₀ load).mpr hload) (e x)).unique (hfield (b x)).2 hg
    change ‖d (b x)‖^2 + heatSlabDataOscillationInternal _ _ _ _ (w (b x)) = _
    rw [h1,h2,he]
  have hsums : (∑ s : B, localMass s) = ∑ x : J, mass x := by
    rw [← equiv.sum_comp localMass]
    exact Finset.sum_congr rfl (fun x _ => hmatch x)
  change |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ s : B, localMass s)| ≤ _ at hpert
  rw [hsums] at hpert
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hpert)).trans (add_le_add hred le_rfl)

theorem oneDimRadauModelTemporalReduction_markedSection_internal
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) ≤ Real.sqrt (∑ i : A, (η i.val).val) / temporalSubdivisionCount k +
      heatRadauDefectStabilityConstantInternal (k.val-2) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalReductionMarkedOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) href A hA

/-- Marked-section A2 with the source’s sharp temporal coefficient. -/
theorem oneDimRadauModelTemporalReduction_markedSection_sharp_internal
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) ≤ Real.sqrt (∑ i : A, (η i.val).val) / temporalSubdivisionCount k +
      Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalReductionMarkedOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_sharp_internal domain tEnd k) href A hA

private theorem sharedSlabEquiv (P S : TimePartition T) :
    ∃ e : (P.slabIntersectionInternal S) ≃ (S.slabIntersectionInternal P),
      ∀ j, P.slab j.val = S.slab (e j).val := by
  classical
  have hmem (P S : TimePartition T) (i) : i ∈ P.slabIntersectionInternal S ↔ ∃ j, P.slab i = S.slab j := by
    simp only [TimePartition.slabIntersectionInternal,Finset.mem_filter,Finset.mem_univ,true_and]
  have hinj (P : TimePartition T) : Function.Injective P.slab := by
    intro i j hij
    by_contra hne
    obtain ⟨t,ht⟩ := P.slab_nonempty i
    exact (P.slabs_disjoint i j hne).le_bot ⟨ht,hij ▸ ht⟩
  have ex (j : P.slabIntersectionInternal S) := (hmem P S j.val).mp j.property
  choose idx hidx using ex
  let f (j : P.slabIntersectionInternal S) : S.slabIntersectionInternal P :=
    ⟨idx j,(hmem S P _).mpr ⟨j.val,(hidx j).symm⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro j l he
      apply Subtype.ext
      apply hinj P
      exact (hidx j).trans ((congrArg S.slab (congrArg Subtype.val he)).trans (hidx l).symm)
    · intro i
      obtain ⟨j,hj⟩ := (hmem S P _).mp i.property
      let v : P.slabIntersectionInternal S := ⟨j,(hmem P S _).mpr ⟨i.val,hj.symm⟩⟩
      exact ⟨v,Subtype.ext (hinj S ((hidx v).symm.trans hj.symm))⟩
  exact ⟨Equiv.ofBijective f bij,hidx⟩

/-- A1 on all retained physical slabs of any reachable mesh. The coarse and
fine sums both use their own actual selected solutions and slab indices. -/
private theorem temporalStabilityCommonOfBound
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C) (href : M.val.Reachable k N.val) :
    let A := M.val.time.slabIntersectionInternal N.val.time
    let B := N.val.time.slabIntersectionInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : A, (η i.val).val)| ≤
      C * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro A B η η' u v
  obtain ⟨d,w,hfield,hpert⟩ := oneDimRadauModelTimeIndicator_perturbationOnPatch_of_bound_internal domain roots tEnd p k
    Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload hC href B
  obtain ⟨e,he⟩ := sharedSlabEquiv N.val.time M.val.time
  let localMass (s : B) := ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (N.val.time.cut_strictMono s.val.castSucc_lt_succ) (w s)
  have hmatch (s : B) : localMass s = (η (e s).val).val := by
    let i := (e s).val
    have hsame : N.val.time.slab s.val = M.val.time.slab i := he s
    obtain ⟨D,g,hD,hg,hη⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain roots tEnd p k
      Cgrad CrCFL Q₀ hQ₀ M load u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd Q₀ load).mpr hload) i).choose_spec.1
    obtain ⟨W,_,hW⟩ := oneDimFixedTrialSlabGradientPolynomial_exists_internal domain roots tEnd M.val p k u i
    have hf := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u N.val s.val
      (hfield s).1 (hW _ _ hsame.subset)
    have hc := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u M.val i
      ((oneDimFixedTrialSlabGradientDefect_self_iff_internal domain roots tEnd M.val p k u i D).mpr hD) (hW _ _ Subset.rfl)
    have hdata := M.val.time.dataOscillation_eq_of_unchanged_slab_internal N.val.time i s.val hsame (k.val-2) _ g (w s) hg (hfield s).2
    have hcut := (Ioc_eq_Ioc_iff (Or.inl (N.val.time.cut_strictMono s.val.castSucc_lt_succ))).mp hsame
    have hlen : N.val.time.slabLength s.val = M.val.time.slabLength i := by
      rw [TimePartition.slabLength,TimePartition.slabLength,hcut.1,hcut.2]
    change localMass s = (η i).val
    calc
      localMass s = ‖D‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _ (M.val.time.cut_strictMono i.castSucc_lt_succ) g := by
        dsimp only [localMass]
        rw [hdata,hf,hc,TimePartition.radauPolynomialDefectLpInternal_norm_sq,TimePartition.radauPolynomialDefectLpInternal_norm_sq,hlen]
      _ = _ := hη.symm
  have hsums : (∑ s : B, localMass s) = ∑ i : A, (η i.val).val := by
    rw [← e.sum_comp (fun i : A => (η i.val).val)]
    exact Finset.sum_congr rfl (fun s _ => hmatch s)
  change |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ s : B, localMass s)| ≤ _ at hpert
  rwa [hsums] at hpert

theorem oneDimRadauModelTemporalStability_commonSlabs_internal (href : M.val.Reachable k N.val) :
    let A := M.val.time.slabIntersectionInternal N.val.time
    let B := N.val.time.slabIntersectionInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : A, (η i.val).val)| ≤
      heatRadauDefectStabilityConstantInternal (k.val-2) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalStabilityCommonOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) href

/-- The exact A1 coefficient on all common slabs of any reachable refinement. -/
theorem oneDimRadauModelTemporalStability_commonSlabs_sharp_internal (href : M.val.Reachable k N.val) :
    let A := M.val.time.slabIntersectionInternal N.val.time
    let B := N.val.time.slabIntersectionInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : A, (η i.val).val)| ≤
      Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalStabilityCommonOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_sharp_internal domain tEnd k) href

/-- A2 in the printed set-difference form. The old and new indicator sums use
their own indices, and the physical perturbation integral is over the removed
old slabs. The mesh transition simultaneously splits the closed marks once. -/
private theorem temporalReductionDifferencesOfBound
    {C : ℝ} (hC : OneDimRadauGradientDefectBoundInternal domain tEnd k C)
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let O := M.val.time.slabDifferenceInternal N.val.time
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : O, (η i.val).val) / temporalSubdivisionCount k ≤
      C * Real.sqrt (∫ t in ⋃ i : O, M.val.time.slab i.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) := by
  obtain ⟨hold,hpatch⟩ := M.val.time.markedSection_difference_union_internal N.val.time k A hA
  subst A
  intro O B η η' u v
  have h := temporalReductionMarkedOfBound domain roots tEnd p k Cgrad CrCFL
    Q₀ hQ₀ M N load u₀ hload hC href O hA
  change Real.sqrt (∑ s : B, (η' s.val).val) ≤ Real.sqrt (∑ i : O, (η i.val).val) / temporalSubdivisionCount k +
    _ * Real.sqrt (∫ t in ⋃ s : B, N.val.time.slab s.val,
      oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) at h
  rw [hpatch] at h
  exact sub_le_iff_le_add'.mpr h

theorem oneDimRadauModelTemporalReduction_physicalDifferences_internal
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let O := M.val.time.slabDifferenceInternal N.val.time
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : O, (η i.val).val) / temporalSubdivisionCount k ≤
      heatRadauDefectStabilityConstantInternal (k.val-2) * Real.sqrt (∫ t in ⋃ i : O, M.val.time.slab i.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalReductionDifferencesOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_gram_internal domain tEnd k) href A hA

/-- The printed A2 coefficient and physical difference regions after one simultaneous marked section. -/
theorem oneDimRadauModelTemporalReduction_physicalDifferences_sharp_internal
    (href : M.val.Reachable k N.val) (A : Finset (Fin M.val.time.slabCount))
    (hA : M.val.time.IsMarkedSectionPartitionInternal k A N.val.time) :
    let O := M.val.time.slabDifferenceInternal N.val.time
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : O, (η i.val).val) / temporalSubdivisionCount k ≤
      Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in ⋃ i : O, M.val.time.slab i.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) :=
  temporalReductionDifferencesOfBound domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload (oneDimRadauGradientDefectBound_sharp_internal domain tEnd k) href A hA

end SpaceTimeOptimality.Optimality
