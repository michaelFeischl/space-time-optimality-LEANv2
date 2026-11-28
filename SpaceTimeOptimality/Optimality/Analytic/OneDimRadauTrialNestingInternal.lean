module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal

/-! Inclusion of the actual interval Radau trial spaces for every reachable
space-time refinement, with literal equality of the underlying global class. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd} (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

/-- Every coarse trial is represented by exactly one fine trial with the
same global L²(V) class. Its same continuous representative still works. -/
theorem oneDimRadauTrial_existsUnique_on_refinement_internal (href : P.Reachable k U)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k) :
    ∃! v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k, v.val.val = u.val.val := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let f := u.val.val
  have hpieces : ∀ j : Fin U.time.slabCount,
      ∃ w : OneDimRadauSlabLpPolynomial domain roots tEnd U j p k,
        w.val = ((Lp.memLp f).mono_measure (show volume.restrict (U.time.slab j) ≤ volume.restrict (Ioo 0 tEnd.val) by
          rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd U.time j]
          exact heatTimeSlabMeasure_le_global_internal tEnd U.time j)).toLp f := by
    intro j
    obtain ⟨i,hs,hr⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P U href).2 j
    obtain ⟨s,he⟩ := u.val.property i
    obtain ⟨W,hd,hW,hval⟩ := s.property
    let w := heatPolynomialModule_evalLp_Ioc_internal (U.time.cut j.castSucc) (U.time.cut j.succ)
      (U.time.cut_strictMono j.castSucc_lt_succ) W
    refine ⟨⟨w,W,hd,fun t ht => oneDimConformingFESpace_subset_of_refines p hr (hW t (hs ht)),rfl⟩,?_⟩
    apply Lp.ext
    have hc : ⇑s.val =ᵐ[volume.restrict (P.time.slab i)] f := by rw [he]; exact MemLp.coeFn_toLp _
    have hco : ⇑s.val =ᵐ[volume.restrict (P.time.slab i)] fun t => PolynomialModule.eval t W := by
      rw [hval]; exact MemLp.coeFn_toLp _
    have hsub := ae_mono (Measure.restrict_mono_set volume hs)
    exact (show ⇑w =ᵐ[volume.restrict (U.time.slab j)] fun t => PolynomialModule.eval t W from MemLp.coeFn_toLp _).trans
      (((hco.symm.trans hc).filter_mono hsub).trans (MemLp.coeFn_toLp _).symm)
  let v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k := ⟨⟨f,hpieces⟩,u.property⟩
  exact ⟨v,rfl,fun v' h => Subtype.ext (Subtype.ext h)⟩

/-- The global continuous representatives of two retaggings of one trial
agree everywhere, including at both endpoints. -/
theorem oneDimRadauTrialContinuousRepresentative_eq_on_refinement_internal
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val) :
    oneDimRadauTrialContinuousRepresentative domain roots tEnd U p k v =
      oneDimRadauTrialContinuousRepresentative domain roots tEnd P p k u := by
  symm
  apply (oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd U p k v _).mpr
  rw [he]
  exact (oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd P p k u _).mp rfl

/-- A fine time slab and its containing old slab use exactly the same
degree-k polynomial of the fixed trial, hence the same time derivative. -/
theorem oneDimRadauTrial_localPolynomial_eq_on_refinement_internal (href : P.Reachable k U)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (j : Fin U.time.slabCount) (hs : U.time.slab j ⊆ P.time.slab i) :
    (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd U p k v j).choose =
      (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd P p k u i).choose := by
  have hU := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd U p k v j
  have hP := oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd P p k u i
  have hd := hP.choose_spec.1
  have hh := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp hs
  have hr := (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k href j i hs).1
  symm
  apply hU.choose_spec.2
  refine ⟨hd.1,fun t ht => oneDimConformingFESpace_subset_of_refines p hr (hd.2.1 t (hs ht)),?_⟩
  intro t ht hglobal
  rw [oneDimRadauTrialContinuousRepresentative_eq_on_refinement_internal p k u v he]
  exact hd.2.2 t (Icc_subset_Icc hh.2 hh.1 ht) hglobal

end SpaceTimeOptimality.Optimality
