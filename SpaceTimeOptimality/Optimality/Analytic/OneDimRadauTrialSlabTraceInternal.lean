module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabLpPolynomialRepresentativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialGlobalLpIntersection
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceH10ClosedInternal
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise polynomial traces of one-dimensional continuous Radau trial classes. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem oneDimRadauTrial_global_eq_localPolynomial_ae
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    ∃ P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Q.time.slab i,
        PolynomialModule.eval t P ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      (u.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
        =ᵐ[volume.restrict (Q.time.slab i)]
          (fun t => PolynomialModule.eval t P)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  obtain ⟨w, hw⟩ := u.val.property i
  obtain ⟨P, hP, _⟩ :=
    oneDimRadauSlabLpPolynomial_existsUnique_representative_internal
      domain rootCount tEnd Q i p k w
  refine ⟨P, hP.1, hP.2.1, ?_⟩
  have hle : volume.restrict (Q.time.slab i) ≤
      volume.restrict (Ioo 0 tEnd.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
    exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i
  have hglobal : MemLp
      (u.val.val : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
      2 (volume.restrict (Q.time.slab i)) :=
    (Lp.memLp u.val.val).mono_measure hle
  have hpoly : MemLp (fun t : ℝ => PolynomialModule.eval t P) 2
      (volume.restrict (Q.time.slab i)) :=
    heatPolynomialModule_eval_memLp_Ioc_internal P
      (Q.time.cut i.castSucc) (Q.time.cut i.succ)
      (Q.time.cut_strictMono i.castSucc_lt_succ)
  apply (MemLp.toLp_eq_toLp_iff hglobal hpoly).mp
  change hglobal.toLp (u.val.val : ℝ → _) =
    heatPolynomialModule_evalLp_Ioc_internal
      (Q.time.cut i.castSucc) (Q.time.cut i.succ)
      (Q.time.cut_strictMono i.castSucc_lt_succ) P
  exact hw.symm.trans hP.2.2

/-- On every actual slab, the continuous representative of the same global
trial `L²(V)` class agrees with its local FE polynomial at both cuts. The
polynomial's left-cut value also lies in the actual slab FE space. -/
theorem oneDimRadauTrial_slabTrace_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    ∀ f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = (u.val.val : ℝ →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t) →
      ∃ P : PolynomialModule ℝ
          (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
        (∀ m : ℕ, k.val < m → P.coeff m = 0) ∧
        (∀ t ∈ Q.time.slab i,
          PolynomialModule.eval t P ∈
            oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
        (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
          ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
            f ⟨t, ht⟩ = PolynomialModule.eval t P) ∧
        PolynomialModule.eval (Q.time.cut i.castSucc) P ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  intro f hf
  obtain ⟨P, hdegree, hFE, hglobalAE⟩ :=
    oneDimRadauTrial_global_eq_localPolynomial_ae
      domain rootCount tEnd Q p k u i
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  have hab : a < b := Q.time.cut_strictMono i.castSucc_lt_succ
  have ha0 : 0 ≤ a := by
    dsimp [a]
    rw [← Q.time.cut_zero]
    exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ tEnd.val := by
    dsimp [b]
    rw [← Q.time.cut_last]
    exact Q.time.cut_strictMono.monotone (Fin.le_last _)
  have hIccSubset : Icc a b ⊆ Icc (0 : ℝ) tEnd.val := by
    intro t ht
    exact ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩
  have hIocSubset : Q.time.slab i ⊆ Icc (0 : ℝ) tEnd.val := by
    intro t ht
    exact hIccSubset ⟨ht.1.le, ht.2⟩
  let f' : ℝ → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
    fun t => if ht : t ∈ Icc (0 : ℝ) tEnd.val then f ⟨t, ht⟩ else 0
  have hfcont : ContinuousOn f' (Icc (0 : ℝ) tEnd.val) := by
    apply (continuousOn_iff_continuous_domRestrict).2
    have hval : (Icc (0 : ℝ) tEnd.val).domRestrict f' =
        (f : Icc (0 : ℝ) tEnd.val → _) := by
      funext ⟨t, ht⟩
      have ht' : 0 ≤ t ∧ t ≤ tEnd.val := ht
      simp [Set.domRestrict, f', Set.mem_Icc, ht']
    rw [hval]
    exact f.continuous
  have hPcont : Continuous (fun t : ℝ => PolynomialModule.eval t P) :=
    heatTemporalPolynomial_eval_continuous_internal P
  have hle : volume.restrict (Q.time.slab i) ≤
      volume.restrict (Ioo 0 tEnd.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
    exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i
  have hfLocal := hf.filter_mono (ae_mono hle)
  have hlocalAE : f' =ᵐ[volume.restrict (Q.time.slab i)]
      (fun t : ℝ => PolynomialModule.eval t P) := by
    filter_upwards [hfLocal, hglobalAE, ae_restrict_mem measurableSet_Ioc] with
      t hft hPt ht
    have htGlobal : t ∈ Icc (0 : ℝ) tEnd.val := hIocSubset ht
    simpa only [f', dif_pos htGlobal] using (hft htGlobal).trans hPt
  have hEqIoc : EqOn f' (fun t : ℝ => PolynomialModule.eval t P)
      (Q.time.slab i) := by
    change EqOn f' (fun t : ℝ => PolynomialModule.eval t P) (Ioc a b)
    exact Measure.eqOn_Ioc_of_ae_eq volume hlocalAE
      (hfcont.mono hIocSubset) hPcont.continuousOn
  have hEqIcc : EqOn f' (fun t : ℝ => PolynomialModule.eval t P)
      (Icc a b) := by
    apply hEqIoc.of_subset_closure
      (hfcont.mono hIccSubset) hPcont.continuousOn Ioc_subset_Icc_self
    change Icc a b ⊆ closure (Ioc a b)
    rw [closure_Ioc (ne_of_lt hab)]
  have hFEleft : PolynomialModule.eval a P ∈
      oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
    have hclosed := oneDimConformingFESpace_isClosed_H10_internal
      domain rootCount p (Q.spatial i)
    have hpre : IsClosed ((fun t : ℝ => PolynomialModule.eval t P) ⁻¹'
        oneDimConformingFESpace domain rootCount p (Q.spatial i)) :=
      hclosed.preimage hPcont
    have hsub : Ioc a b ⊆ (fun t : ℝ => PolynomialModule.eval t P) ⁻¹'
        oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
      intro t ht
      exact hFE t ht
    have haClosure : a ∈ closure (Ioc a b) := by
      rw [closure_Ioc (ne_of_lt hab)]
      exact ⟨le_rfl, hab.le⟩
    exact (closure_minimal hsub hpre) haClosure
  refine ⟨P, hdegree, hFE, ?_, hFEleft⟩
  intro t ht htGlobal
  have ht' : 0 ≤ t ∧ t ≤ tEnd.val := htGlobal
  simpa [f', Set.mem_Icc, ht'] using hEqIcc ht

end SpaceTimeOptimality.Optimality
