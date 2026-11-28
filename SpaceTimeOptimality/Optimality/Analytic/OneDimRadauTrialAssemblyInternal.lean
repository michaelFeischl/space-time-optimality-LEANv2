module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocInternal
import Mathlib.Topology.Order.ProjIcc

/-! Realization of a continuous family of physical slab polynomials as an
element of the installed one-dimensional global trial space. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Every continuous representative with the stipulated FE-polynomial
restrictions is realized by an actual global L²(V) trial. -/
theorem oneDimRadauTrial_exists_of_continuous_slab_polynomials
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∀ (f : ContinuousMap (Icc (0 : ℝ) tEnd.val) (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain))
      (P : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)),
      (∀ i m, k.val < m → (P i).coeff m = 0) →
      (∀ i t, t ∈ Q.time.slab i → PolynomialModule.eval t (P i) ∈
        oneDimConformingFESpace domain rootCount p (Q.spatial i)) →
      (∀ i t, t ∈ Q.time.slab i → ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
        f ⟨t, ht⟩ = PolynomialModule.eval t (P i)) →
      ∃ u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k,
        oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u = f) := by
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro f P hdeg hFE hagree
  let V := SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let F : ℝ → V := fun t => f (projIcc 0 tEnd.val tEnd.property.le t)
  have hF : Continuous F := f.continuous.comp continuous_projIcc
  have hFmem : MemLp F 2 μ := by
    letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo 0 tEnd.val)))
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hF :
      IsCompact (F '' Icc (0 : ℝ) tEnd.val)).isBounded.exists_norm_le
    apply MemLp.of_bound hF.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := tEnd.val))] with t ht
    exact hC _ ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  let z := hFmem.toLp F
  have hz : (z : ℝ → V) =ᵐ[μ] F := hFmem.coeFn_toLp
  have hf : ∀ᵐ t ∂μ, ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val, f ⟨t, ht⟩ = z t := by
    filter_upwards [hz] with t h ht
    simpa only [F, projIcc_of_mem tEnd.property.le ht] using h.symm
  have hslab (i : Fin Q.time.slabCount) : volume.restrict (Q.time.slab i) ≤ μ := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
    exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i
  let zpiece : OneDimRadauPiecewiseLpPolynomial domain rootCount tEnd Q p k := by
    refine ⟨z, fun i => ?_⟩
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    have hab : a < b := Q.time.cut_strictMono i.castSucc_lt_succ
    let w := heatPolynomialModule_evalLp_Ioc_internal a b hab (P i)
    refine ⟨⟨w, ⟨P i, hdeg i, hFE i, rfl⟩⟩, ?_⟩
    apply (MemLp.toLp_eq_toLp_iff (heatPolynomialModule_eval_memLp_Ioc_internal (P i) a b hab)
      ((Lp.memLp z).mono_measure (hslab i))).mpr
    have hfae := hf.filter_mono (ae_mono (hslab i))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b)), hfae] with t ht he
    have h0 : 0 ≤ a := by
      rw [← Q.time.cut_zero]; exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
    have hT : b ≤ tEnd.val := by
      rw [← Q.time.cut_last]; exact Q.time.cut_strictMono.monotone (Fin.le_last _)
    have hglobal : t ∈ Icc (0 : ℝ) tEnd.val := ⟨h0.trans ht.1.le, ht.2.trans hT⟩
    exact (hagree i t ht hglobal).symm.trans (he hglobal)
  let u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k := ⟨zpiece, f, hf⟩
  exact ⟨u, ((oneDimRadauTrialContinuousRepresentative_iff domain rootCount tEnd Q p k u f).mpr hf).symm⟩

end SpaceTimeOptimality.Optimality
