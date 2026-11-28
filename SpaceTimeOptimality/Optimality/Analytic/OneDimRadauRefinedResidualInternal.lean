module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSameEndpointSpaceRestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointProjectionFinalChildInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERefinedCellPolynomialInternal

/-! On an actual descendant prism the residual of the same coarse trial
is exactly the restriction of its original physical residual. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  {P U : OneDimSpaceTimeMesh domain roots tEnd}

private theorem subcell_restrict_global {M N : OneDimForestMesh domain roots}
    (T : {c : SpatialInterval // c ∈ M.cells}) (J : {c : SpatialInterval // c ∈ N.cells})
    (hJ : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
    (f : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :
    oneDimSubcellL2RestrictionInternal T.val J.val hJ (oneDimCellL2RestrictionInternal M T f) =
      oneDimCellL2RestrictionInternal N J f := by
  apply Lp.ext
  exact (oneDimSubcellL2RestrictionInternal_ae _ _ hJ _).trans
    (((oneDimCellL2RestrictionInternal_ae M T f).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hJ))).trans (oneDimCellL2RestrictionInternal_ae N J f).symm)

private theorem laplacian_eq_of_eq (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain roots)
    (J : {c : SpatialInterval // c ∈ M.cells}) {a b : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain}
    (ha : a ∈ oneDimConformingFESpace domain roots p M)
    (hb : b ∈ oneDimConformingFESpace domain roots p M) (he : a = b) :
    oneDimFECellLaplacianLpInternal domain roots p M a ha J =
      oneDimFECellLaplacianLpInternal domain roots p M b hb J := by
  subst b
  rfl

/-- For a single global trial in the nested trial spaces, spatial restriction
of its time-restricted parent residual gives the actual child estimator field.
The load is arbitrary in global L². -/
theorem oneDimRadauPrismResidual_eq_restriction_internal (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd P p k)
    (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U p k) (he : v.val.val = u.val.val)
    (i : Fin P.time.slabCount) (j : Fin U.time.slabCount) (hI : U.time.slab j ⊆ P.time.slab i)
    (T : {c : SpatialInterval // c ∈ (P.spatial i).cells}) (J : {c : SpatialInterval // c ∈ (U.spatial j).cells})
    (hJ : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    let hb := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp hI
    let R := oneDimSubcellL2RestrictionInternal T.val J.val hJ
    oneDimRadauPrismResidualInternal domain roots tEnd U p k v j J f =
      R.compLp (heatIocL2RestrictionInternal hb.2 hb.1
        (oneDimRadauPrismResidualInternal domain roots tEnd P p k u i T f)) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro hb R
  let G := oneDimRadauPrismResidualInternal domain roots tEnd P p k u i T f
  let g := heatIocL2RestrictionInternal hb.2 hb.1 G
  have hμ := ae_mono (Measure.restrict_mono_set volume hI)
  have hco := (oneDimRadauPrismResidualInternal_ae domain roots tEnd P p k u i T f).filter_mono hμ
  have hfi := oneDimRadauPrismResidualInternal_ae domain roots tEnd U p k v j J f
  have hp := oneDimRadauTrial_localPolynomial_eq_on_refinement_internal p k href u v he i j hI
  have hrep := oneDimRadauTrialContinuousRepresentative_eq_on_refinement_internal p k u v he
  have hs := (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k href j i hI).1
  apply Lp.ext
  filter_upwards [hco,hfi, R.coeFn_compLp g,heatIocL2RestrictionInternal_ae hb.2 hb.1 G,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := U.time.cut j.castSucc) (b := U.time.cut j.succ))]
    with t hparent hchild hcomp htime ht
  let a := (hparent (hI ht)).choose
  let b := (hchild ht).choose
  have ha := (hparent (hI ht)).choose_spec.1
  have hb' := (hchild ht).choose_spec.1
  have heA := (hparent (hI ht)).choose_spec.2
  have heB := (hchild ht).choose_spec.2
  have hab : b.val = a.val := hb'.trans ((DFunLike.congr_fun hrep _).trans ha.symm)
  have hLap : R (oneDimFECellLaplacianLpInternal domain roots p (P.spatial i) a.val
        (oneDimFE_submodule_mem_internal domain roots p _ a) T) =
      oneDimFECellLaplacianLpInternal domain roots p (U.spatial j) b.val
        (oneDimFE_submodule_mem_internal domain roots p _ b) J := by
    let hfine := oneDimConformingFESpace_subset_of_refines p hs
      (oneDimFE_submodule_mem_internal domain roots p _ a)
    apply Eq.trans (b := oneDimFECellLaplacianLpInternal domain roots p (U.spatial j) a.val hfine J)
    · apply Lp.ext
      exact (oneDimSubcellL2RestrictionInternal_ae _ _ hJ _).trans
        (oneDimFECellLaplacian_refined_internal p hs a.val (oneDimFE_submodule_mem_internal domain roots p _ a) J T hJ).symm
    · exact laplacian_eq_of_eq p _ J hfine _ hab.symm
  let W := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd P p k u i).choose
  let ft := f t
  let dt := spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))
  let Rf := oneDimCellL2RestrictionInternal (U.spatial j) J
  let Rc := oneDimCellL2RestrictionInternal (P.spatial i) T
  let lapA := oneDimFECellLaplacianLpInternal domain roots p (P.spatial i) a.val
    (oneDimFE_submodule_mem_internal domain roots p _ a) T
  let lapB := oneDimFECellLaplacianLpInternal domain roots p (U.spatial j) b.val
    (oneDimFE_submodule_mem_internal domain roots p _ b) J
  have hParentValue : G t = Rc ft - Rc dt + lapA := heA
  let dtAt := fun z : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) =>
    Rf ft - Rf (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal z))) + lapB
  have hChildValue : oneDimRadauPrismResidualInternal domain roots tEnd U p k v j J f t = Rf ft - Rf dt + lapB :=
    heB.trans (congrArg dtAt hp)
  have hfield : R (Rc ft - Rc dt + lapA) = Rf ft - Rf dt + lapB := by
    rw [map_add,map_sub,hLap,show R (Rc ft) = Rf ft from subcell_restrict_global T J hJ ft,
      show R (Rc dt) = Rf dt from subcell_restrict_global T J hJ dt]
  exact hChildValue.trans (hfield.symm.trans ((congrArg R (hParentValue.symm.trans htime.symm)).trans hcomp.symm))

end SpaceTimeOptimality.Optimality
