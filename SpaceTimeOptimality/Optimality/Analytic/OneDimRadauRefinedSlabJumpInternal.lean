module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRefinedFaceJumpInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointProjectionFinalChildInternal

/-! Inherited and newly created jumps of a fixed trial as actual scalar
Bochner fields on the descendant time slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}

/-- For a retagging of the coarse trial the signed jump on every new prism
face is either the time restriction of the original jump at that coordinate,
or the zero L² field when the spatial face is new. -/
theorem oneDimRadauFaceJump_eq_restriction_internal (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (j : Fin U.time.slabCount) (hI : U.time.slab j ⊆ P.time.slab i)
    (x : {y : ℝ // y ∈ (U.spatial j).interiorFaceCoordinates}) :
    letI := Classical.propDecidable
    let hends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp hI
    oneDimRadauFaceJumpOnSlabInternal domain roots tEnd U p k v j x =
      if hx : x.val ∈ (P.spatial i).interiorFaceCoordinates then
        heatIocL2RestrictionInternal hends.2 hends.1
          (oneDimRadauFaceJumpOnSlabInternal domain roots tEnd P p k u i ⟨x.val,hx⟩)
      else 0 := by
  classical
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro hends
  let f := oneDimRadauTrialContinuousRepresentative domain roots tEnd P p k u
  let g := oneDimRadauTrialContinuousRepresentative domain roots tEnd U p k v
  have heq : g = f := oneDimRadauTrialContinuousRepresentative_eq_on_refinement_internal p k u v he
  have hμ := ae_mono (Measure.restrict_mono_set volume hI)
  have hS := (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k href j i hI).1
  have hJ := (oneDimRadauFaceJumpOnSlab_existsUnique_internal domain roots tEnd U p k v j x).choose_spec.1
  have hpoly := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd P p k u i).choose_spec.1
  let T := oneDimConformingFESpaceSubmodule domain roots p (P.spatial i)
  let V := oneDimConformingFESpaceSubmodule domain roots p (U.spatial j)
  have hfun (t : ℝ) (ht : t ∈ U.time.slab j) (b : V) (hb : b.val = g ⟨t,oneDimSlab_mem_global_internal U j ⟨t,ht⟩⟩) :
      ∃ a : T, a.val = b.val := by
    have hti := hI ht
    have hc := hpoly.2.2 t ⟨hti.1.le,hti.2⟩ (oneDimSlab_mem_global_internal U j ⟨t,ht⟩)
    have hmem := hpoly.2.1 t hti
    rw [← hc] at hmem
    refine ⟨⟨b.val,?_⟩,rfl⟩
    rw [← SetLike.mem_coe,oneDimConformingFESpaceSubmodule_coe,hb,heq]
    exact hmem
  have htmem := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := U.time.cut j.castSucc) (b := U.time.cut j.succ))
  split
  next hx =>
    let x₀ : {z : ℝ // z ∈ (P.spatial i).interiorFaceCoordinates} := ⟨x.val,hx⟩
    let G := oneDimRadauFaceJumpOnSlabInternal domain roots tEnd P p k u i x₀
    have hG := ((oneDimRadauFaceJumpOnSlab_existsUnique_internal domain roots tEnd P p k u i x₀).choose_spec.1).filter_mono hμ
    apply Lp.ext
    filter_upwards [hJ,hG,heatIocL2RestrictionInternal_ae hends.2 hends.1 G,htmem] with t ht hs hR hm
    obtain ⟨b,hb,hval⟩ := ht hm
    obtain ⟨a,ha,hOld⟩ := hs (hI hm)
    have hab : b.val = a.val := hb.trans ((DFunLike.congr_fun heq _).trans ha.symm)
    have hfix := oneDimFEFaceJump_refined_internal p hS a.val (oneDimFE_submodule_mem_internal domain roots p _ a) x
    simp only [dite_eq_left hx] at hfix
    have bhe : b = ⟨a.val,by rw [← hab]; exact b.property⟩ := Subtype.ext hab
    exact hval.trans ((congrArg (oneDimFEFaceJumpContinuousLinearInternal domain roots p _ x) bhe).trans
      (hfix.trans (hOld.symm.trans hR.symm)))
  next hx =>
    apply Lp.ext
    filter_upwards [hJ,htmem,Lp.coeFn_zero ℝ 2 (volume.restrict (U.time.slab j))] with t ht hm hzero
    obtain ⟨b,hb,hval⟩ := ht hm
    obtain ⟨a,ha⟩ := hfun t hm b hb
    have hfix := oneDimFEFaceJump_refined_internal p hS a.val (oneDimFE_submodule_mem_internal domain roots p _ a) x
    simp only [dite_eq_right hx] at hfix
    have bhe : b = ⟨a.val,by rw [ha]; exact b.property⟩ := Subtype.ext ha.symm
    exact hval.trans ((congrArg (oneDimFEFaceJumpContinuousLinearInternal domain roots p _ x) bhe).trans
      (hfix.trans hzero.symm))

end SpaceTimeOptimality.Optimality
