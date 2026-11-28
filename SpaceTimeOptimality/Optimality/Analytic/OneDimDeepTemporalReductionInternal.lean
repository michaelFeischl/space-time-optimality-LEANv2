module

public import SpaceTimeOptimality.Optimality.Analytic.HeatDeepTimeSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimModelTemporalStabilityReductionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedTrialSpatialReductionInternal

/-! Temporal estimator reduction over all depths of actual reachable time refinement. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0 < t}}

private theorem parent_unique (P S : TimePartition T) {i j : Fin P.slabCount} {s : Fin S.slabCount}
    (hi : S.slab s ⊆ P.slab i) (hj : S.slab s ⊆ P.slab j) : i = j := by
  by_contra hne
  obtain ⟨t,ht⟩ := S.slab_nonempty s
  exact (P.slabs_disjoint _ _ hne).le_bot ⟨hi ht,hj ht⟩

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (M N : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd Q₀ load)

include hload in
/-- The coarse solution has its actual Radau defect and the fixed load has its
actual weak derivative on every slab of an arbitrarily deeply refined mesh. -/
theorem oneDimRadau_fixedTrialTemporalFields_exists_internal (href : M.val.Reachable k N.val) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
      unfold SpatialH10Dual
      infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    ∃ (d : (s : Fin N.val.time.slabCount) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s)))
      (w : (s : Fin N.val.time.slabCount) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.castSucc) (N.val.time.cut s.succ)))),
      ∀ s, OneDimFixedTrialSlabGradientDefectInternal domain roots tEnd M.val p k u N.val s (d s) ∧
        HasSlabLoadDerivativeInternal f (N.val.time.cut s.castSucc) (N.val.time.cut s.succ) (w s) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
    unfold SpatialH10Dual
    infer_instance
  intro f u
  have parent (s : Fin N.val.time.slabCount) := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k M.val N.val href).2 s
  choose i hi _ using parent
  have poly (s : Fin N.val.time.slabCount) := oneDimFixedTrialSlabGradientPolynomial_exists_internal domain roots tEnd M.val p k u (i s)
  choose W _ hW using poly
  have deriv (s : Fin N.val.time.slabCount) := (oneDimLoadDerivative_existsUnique_on_reachable_slab domain roots tEnd k
    Q₀ N.val N.property.1 load ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd Q₀ load).mpr hload) s).exists
  choose w hw using deriv
  exact ⟨fun s => N.val.time.radauPolynomialDefectLpInternal s (k.val-2) (W s),w,fun s => ⟨hW s _ s (hi s),hw s⟩⟩

/-- Sum the energy of the fixed coarse solution over all fine time descendants
of a single coarse slab. A removed slab contracts by the squared m-section
factor and a retained slab keeps its energy. Both fields may be any physical
witnesses of the gradient defect and weak load derivative. -/
theorem oneDimRadauModelTimeIndicatorSq_fixedTrial_deepDescendants_internal
    (href : M.val.Reachable k N.val) (i : Fin M.val.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    ∀ (d : (s : Fin N.val.time.slabCount) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (N.val.time.slab s)))
      (w : (s : Fin N.val.time.slabCount) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
        (volume.restrict (Ioo (N.val.time.cut s.castSucc) (N.val.time.cut s.succ)))),
      (∀ s, OneDimFixedTrialSlabGradientDefectInternal domain roots tEnd M.val p k u N.val s (d s) ∧
        HasSlabLoadDerivativeInternal f (N.val.time.cut s.castSucc) (N.val.time.cut s.succ) (w s)) →
      let mass := fun s : Fin N.val.time.slabCount => ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
        (N.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
      let old := (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload i).val
      let S := N.val.time.descendantSlabsInternal M.val.time i
      ((∀ s, M.val.time.slab i ≠ N.val.time.slab s) → (∑ s : S, mass s.val) ≤ old/(temporalSubdivisionCount k:ℝ)^2) ∧
      ((∃ s, M.val.time.slab i = N.val.time.slab s) → (∑ s : S, mass s.val) = old) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro f u d w hfield mass old S
  have hI (s : S) : N.val.time.slab s.val ⊆ M.val.time.slab i := (N.val.time.mem_descendantSlabsInternal _ i _).mp s.property
  obtain ⟨D,g,hD,hg,hη⟩ := (oneDimRadauTemporalIndicatorSq_existsUnique_internal domain roots tEnd p k
    Cgrad CrCFL Q₀ hQ₀ M load u₀ ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd Q₀ load).mpr hload) i).choose_spec.1
  obtain ⟨W,_,hW⟩ := oneDimFixedTrialSlabGradientPolynomial_exists_internal domain roots tEnd M.val p k u i
  have hc := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u M.val i
    ((oneDimFixedTrialSlabGradientDefect_self_iff_internal domain roots tEnd M.val p k u i D).mpr hD) (hW _ _ Subset.rfl)
  have hf (s : S) := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u N.val s.val
    (hfield s.val).1 (hW _ _ (hI s))
  change old = ‖D‖^2 + _ at hη
  constructor
  · intro absent
    have htime := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k M.val N.val href).1
    have hlen (q : S) : N.val.time.slabLength q.val ≤ M.val.time.slabLength i / temporalSubdivisionCount k := by
      obtain ⟨j,hsub,he⟩ := M.val.time.equalMSectionRefinement_parentLength_internal N.val.time k htime q.val
      obtain rfl := parent_unique M.val.time N.val.time (hI q) hsub
      exact he.resolve_left (fun e => absent q.val e.symm)
    have hr := M.val.time.radauDefect_deep_sum_le_internal N.val.time i S hI k hlen W
    have ho := M.val.time.dataOscillation_deep_sum_le_internal N.val.time i S hI k hlen g hg
      (fun s => w s.val) (fun s => (hfield s.val).2)
    dsimp only [mass]
    rw [Finset.sum_add_distrib,hη,hc,add_div]
    simp_rw [hf]
    exact add_le_add hr ho
  · rintro ⟨q,hq⟩
    let q₀ : S := ⟨q,(N.val.time.mem_descendantSlabsInternal M.val.time i q).mpr hq.symm.subset⟩
    have hs (s : S) : s = q₀ := Subtype.ext (parent_unique N.val.time N.val.time (s := s.val) Subset.rfl ((hI s).trans hq.subset))
    rw [Finset.sum_eq_single q₀]
    · have hdata := M.val.time.dataOscillation_eq_of_unchanged_slab_internal N.val.time i q hq.symm (k.val-2) _ g (w q) hg (hfield q).2
      have hcut := (Ioc_eq_Ioc_iff (Or.inl (N.val.time.cut_strictMono q.castSucc_lt_succ))).mp hq.symm
      have hlen : N.val.time.slabLength q = M.val.time.slabLength i := by
        rw [TimePartition.slabLength,TimePartition.slabLength,hcut.1,hcut.2]
      have hdef := hf q₀
      change d q = _ at hdef
      change ‖d q‖^2 + _ = old
      rw [hη,hdata,hdef,hc,TimePartition.radauPolynomialDefectLpInternal_norm_sq,TimePartition.radauPolynomialDefectLpInternal_norm_sq,hlen]
    · intro s _ hne
      exact (hne (hs s)).elim
    · simp

/-- Arbitrary-depth refinements partition the newly created slabs by the
removed coarse slabs. This gives equality of both time regions and a
count-once reindexing formula for every real weight. -/
theorem TimePartition.deepDifference_accounting_internal (P U : TimePartition T)
    (k : {q : ℕ // 2 ≤ q}) (href : P.IsEqualMSectionRefinement k U) :
    let O := P.slabDifferenceInternal U
    let B := U.slabDifferenceInternal P
    (⋃ s : B, U.slab s.val) = (⋃ i : O, P.slab i.val) ∧
      ∀ F : Fin U.slabCount → ℝ, (∑ q : B, F q.val) = ∑ i : O, ∑ q : U.descendantSlabsInternal P i.val, F q.val := by
  classical
  intro O B
  choose π hπ _ using P.equalMSectionRefinement_parentLength_internal U k href
  have hem (A D : TimePartition T) (s : Fin A.slabCount) : s ∈ A.slabDifferenceInternal D ↔ ∀ i, A.slab s ≠ D.slab i := by
    simp only [slabDifferenceInternal,Finset.mem_filter,Finset.mem_univ,true_and]
  have hz (s : Fin U.slabCount) : s ∈ B ↔ π s ∈ O := by
    rw [hem,hem]
    constructor
    · intro hn q hq
      have hsq := parent_unique U U (s := s) Subset.rfl ((hπ s).trans hq.subset)
      exact hn (π s) ((congrArg U.slab hsq).trans hq.symm)
    · intro hn i hi
      have hpi := parent_unique P U (hπ s) hi.subset
      exact hn s ((congrArg P.slab hpi).trans hi.symm)
  constructor
  · ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨⟨π s.val,(hz _).mp s.property⟩,hπ s.val hs⟩
    · rintro ⟨i,hi⟩
      have ht : t ∈ ⋃ s, U.slab s := by
        rw [U.iUnion_slab_eq_Ioc,← P.iUnion_slab_eq_Ioc]
        exact mem_iUnion.mpr ⟨i.val,hi⟩
      obtain ⟨s,hs⟩ := mem_iUnion.mp ht
      have howner : π s = i.val := by
        by_contra hn
        exact (P.slabs_disjoint _ _ hn).le_bot ⟨hπ s hs,hi⟩
      exact ⟨⟨s,(hz _).mpr (howner ▸ i.property)⟩,hs⟩
  · intro F
    have hfilter (i : Fin P.slabCount) (hi : i ∈ O) :
        B.filter (fun s => π s = i) = U.descendantSlabsInternal P i := by
      ext q
      rw [Finset.mem_filter,U.mem_descendantSlabsInternal]
      constructor
      · rintro ⟨_,e⟩
        exact e ▸ hπ q
      · intro h
        have e := parent_unique P U (hπ q) h
        exact ⟨(hz q).mpr (e ▸ hi),e⟩
    simp only [Finset.sum_coe_sort]
    rw [← Finset.sum_fiberwise_of_maps_to (fun q (hq : q ∈ B) => (hz q).mp hq) F]
    exact (Finset.sum_congr rfl (fun i hi => congrArg (fun S : Finset (Fin U.slabCount) => ∑ q ∈ S, F q) (hfilter i hi))).trans
      (Finset.sum_coe_sort O (fun i => ∑ q ∈ U.descendantSlabsInternal P i, F q)).symm

/-- The manuscript's temporal A2 estimate on every reachable 1D refinement.
The perturbation uses both selected solutions on precisely the union of the
removed coarse slabs. -/
theorem oneDimRadauModelTemporalReduction_deepPhysicalDifferences_sharp_internal (href : M.val.Reachable k N.val) :
    let O := M.val.time.slabDifferenceInternal N.val.time
    let B := N.val.time.slabDifferenceInternal M.val.time
    let η := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀ hload
    let η' := oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀ hload
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M load u₀
    let v := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ N load u₀
    Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ i : O, (η i.val).val) / temporalSubdivisionCount k ≤
      Real.sqrt (4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * Real.sqrt (∫ t in ⋃ i : O, M.val.time.slab i.val,
        oneDimTrialGradientChangeDensityInternal domain roots tEnd p k M.val N.val u v t) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro O B η η' u v
  obtain ⟨d,w,hfield⟩ := oneDimRadau_fixedTrialTemporalFields_exists_internal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload href
  let mass (s : Fin N.val.time.slabCount) := ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (N.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
  obtain ⟨hregion,hsum⟩ := M.val.time.deepDifference_accounting_internal N.val.time k
    (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k M.val N.val href).1
  have hfix : (∑ s : B, mass s.val) ≤ (∑ i : O, (η i.val).val)/(temporalSubdivisionCount k:ℝ)^2 := by
    rw [hsum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    apply (oneDimRadauModelTimeIndicatorSq_fixedTrial_deepDescendants_internal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀
      M N load u₀ hload href i.val d w hfield).1
    exact (Finset.mem_filter.mp i.property).2
  have hroot := Real.sqrt_le_sqrt hfix
  rw [Real.sqrt_div (Finset.sum_nonneg fun i _ => (η i.val).property),Real.sqrt_sq (Nat.cast_nonneg _)] at hroot
  obtain ⟨d',w',hfield',hpert⟩ := oneDimRadauModelTimeIndicator_perturbationOnPatch_sharp_internal
    domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ M N load u₀ hload href B
  have hD (s : B) := oneDimFixedTrialSlabGradientDefect_unique_internal domain roots tEnd M.val p k u N.val s.val
    (hfield' s).1 (hfield s.val).1
  have hw (s : B) := (oneDimLoadDerivative_existsUnique_on_reachable_slab domain roots tEnd k Q₀ N.val N.property.1 load
    ((oneDimLoad_initialSlabRegularity_iff_weak_internal domain roots tEnd Q₀ load).mpr hload) s.val).unique (hfield' s).2 (hfield s.val).2
  simp_rw [hD,hw] at hpert
  change |Real.sqrt (∑ s : B, (η' s.val).val) - Real.sqrt (∑ s : B, mass s.val)| ≤ _ at hpert
  rw [hregion] at hpert
  exact sub_le_iff_le_add'.mpr ((sub_le_iff_le_add'.mp ((le_abs_self _).trans hpert)).trans (add_le_add hroot le_rfl))

end SpaceTimeOptimality.Optimality
