module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCellLaplacianOnSlabInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal

/-! The physical 1D element residual f − ∂ₜu + Δu of the model. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
  (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
  (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

private theorem slabMeasure_le_global :
    volume.restrict (Q.time.slab i) ≤ volume.restrict (Ioo 0 tEnd.val) := by
  change volume.restrict (Ioc _ _) ≤ _
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i

/-- The three fields are subtracted and added in the same Bochner L² space
on the actual time slab with spatial measure on the physical closed cell. -/
noncomputable def oneDimRadauPrismResidualInternal
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    Lp (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2 (volume.restrict (Q.time.slab i)) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let R := oneDimCellL2RestrictionInternal (Q.spatial i) T
  let V := spatialH10ValueContinuousInternal ⟨1, by decide⟩ domain.openDomain
  let f := ((Lp.memLp load).mono_measure (slabMeasure_le_global domain rootCount tEnd Q i)).toLp load
  let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i).choose
  let dt := heatPolynomialModuleDerivativeInternal P
  let d : Lp (SpatialH10 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Q.time.slab i)) :=
    heatPolynomialModule_evalLp_Ioc_internal (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ) dt
  exact R.compLp f - (R.comp V).compLp d + oneDimRadauCellLaplacianOnSlabInternal domain rootCount tEnd Q p k u i T

/-- The L² class realizes the manuscript's element residual for almost every
time, using the derivative of the outgoing slab polynomial and the physical
cellwise Laplacian of the trial's finite element slice. -/
theorem oneDimRadauPrismResidualInternal_ae
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain rootCount tEnd Q p k u i).choose
    let R := oneDimCellL2RestrictionInternal (Q.spatial i) T
    ∀ᵐ t ∂(volume.restrict (Q.time.slab i)), ∀ ht : t ∈ Q.time.slab i,
      ∃ w : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i),
        w.val = oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
          ⟨t,oneDimSlab_mem_global_internal Q i ⟨t, ht⟩⟩ ∧
        oneDimRadauPrismResidualInternal domain rootCount tEnd Q p k u i T load t =
          R (load t) - R (spatialH10ValueContinuousInternal _ _
            (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))) +
          oneDimFECellLaplacianLpInternal domain rootCount p (Q.spatial i) w.val
            (oneDimFE_submodule_mem_internal domain rootCount p _ w) T := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  intro P R
  let V := spatialH10ValueContinuousInternal ⟨1, by decide⟩ domain.openDomain
  let hf := (Lp.memLp load).mono_measure (slabMeasure_le_global domain rootCount tEnd Q i)
  let f := hf.toLp load
  let dt := heatPolynomialModuleDerivativeInternal P
  let hm := heatPolynomialModule_eval_memLp_Ioc_internal dt _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
  let d : Lp (SpatialH10 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Q.time.slab i)) :=
    hm.toLp (fun t => PolynomialModule.eval t dt)
  let L := oneDimRadauCellLaplacianOnSlabInternal domain rootCount tEnd Q p k u i T
  filter_upwards [Lp.coeFn_add (R.compLp f - (R.comp V).compLp d) L,
    Lp.coeFn_sub (R.compLp f) ((R.comp V).compLp d), R.coeFn_compLp f, (R.comp V).coeFn_compLp d,
    hf.coeFn_toLp, hm.coeFn_toLp, oneDimRadauCellLaplacianOnSlabInternal_ae domain rootCount tEnd Q p k u i T]
    with t hadd hsub hR hV hf' hd' hL
  intro ht
  obtain ⟨w,hw,hΔ⟩ := hL ht
  refine ⟨w,hw,?_⟩
  change (R.compLp f - (R.comp V).compLp d + L) t = _
  change L t = _ at hΔ
  have hfa : f t = load t := hf'
  have hda : d t = PolynomialModule.eval t dt := hd'
  simpa only [Pi.add_apply, Pi.sub_apply, hsub, hR, hV, hfa, hda, hΔ, ContinuousLinearMap.comp_apply] using hadd

end SpaceTimeOptimality.Optimality
