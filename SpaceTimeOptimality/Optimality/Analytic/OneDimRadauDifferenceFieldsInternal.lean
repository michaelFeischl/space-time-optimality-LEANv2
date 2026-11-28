module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialDifferenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSpatialEstimatorFieldNormInternal

/-! Cancellation of the common load and subtraction of the signed physical
fluxes on a fixed interval mesh. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
  (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

private theorem derivative_eval_sub {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v u : PolynomialModule ℝ Z) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (v-u)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal v) -
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal u) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (v-u) t).unique
  simp only [map_sub]
  exact (heatPolynomialModule_hasDerivAt_eval_internal v t).sub
    (heatPolynomialModule_hasDerivAt_eval_internal u t)

private theorem affine_residual_sub {E : Type*} [AddCommGroup E] {f z v u e dv du de lv lu le : E}
    (hv : v = f-dv+lv) (hu : u = f-du+lu) (he : e = z-de+le)
    (hz : z = 0) (hd : de = dv-du) (hl : le = lv-lu) : v-u = e := by
  rw [hv,hu,he,hz,hd,hl]
  abel

/-- For the genuine difference trial the element residual with zero data equals
the difference of the two element residuals with their common load. -/
theorem oneDimRadauPrismResidual_difference_internal
    (v u e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let rep := oneDimRadauTrialContinuousRepresentative domain roots tEnd Q p k
    let P := fun w => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k w i).choose
    rep e = rep v - rep u → P e = P v - P u →
      oneDimRadauPrismResidualInternal domain roots tEnd Q p k v i T load -
        oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T load =
        oneDimRadauPrismResidualInternal domain roots tEnd Q p k e i T 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro rep P hrep hP
  let F := fun w f => oneDimRadauPrismResidualInternal domain roots tEnd Q p k w i T f
  let R := oneDimCellL2RestrictionInternal (Q.spatial i) T
  let V := spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let D := oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T
  have hz := (Lp.coeFn_zero (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))).filter_mono
    (ae_mono (show volume.restrict (Q.time.slab i) ≤ volume.restrict (Ioo 0 tEnd.val) by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
      exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i))
  have h := fun w f => oneDimRadauPrismResidualInternal_ae domain roots tEnd Q p k w i T f
  apply Lp.ext
  filter_upwards [h v load,h u load,h e 0,hz,Lp.coeFn_sub (F v load) (F u load),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))]
    with t hv hu he hzero hsub ht
  obtain ⟨vₜ,hvₜ,hvF⟩ := hv ht
  obtain ⟨uₜ,huₜ,huF⟩ := hu ht
  obtain ⟨eₜ,heₜ,heF⟩ := he ht
  have hval : eₜ = vₜ-uₜ := Subtype.ext <| heₜ.trans ((congrArg (fun c => c ⟨t,oneDimSlab_mem_global_internal Q i ⟨t,ht⟩⟩) hrep).trans (congrArg₂ (·-·) hvₜ.symm huₜ.symm))
  have hres (w) (f) (s : oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i))
      (hw : F w f t = R (f t) - R (V (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P w)))) +
        oneDimFECellLaplacianLpInternal domain roots p _ s.val (oneDimFE_submodule_mem_internal domain roots p _ s) T) :
      F w f t = R (f t) - R (V (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P w)))) + D s :=
    hw.trans (congrArg (_ + ·) (oneDimFECellLaplacianContinuousLinearInternal_apply domain roots p _ T s).symm)
  change (F v load - F u load) t = F e 0 t
  refine hsub.trans (affine_residual_sub (hres v load vₜ hvF) (hres u load uₜ huF) (hres e 0 eₜ heF) ?_ ?_ ?_)
  · exact (congrArg R hzero).trans R.map_zero
  · let derivVal := fun A : PolynomialModule ℝ (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal A)
    have hd : derivVal (P e) = derivVal (P v) - derivVal (P u) :=
      (congrArg derivVal hP).trans (derivative_eval_sub _ _ t)
    exact (congrArg (R.comp V) hd).trans ((R.comp V).map_sub _ _)
  · exact (congrArg D hval).trans (D.map_sub _ _)

/-- The signed flux jump field of the difference trial is the difference of
the two signed fields at the same physical interior face. -/
theorem oneDimRadauFaceJump_difference_internal
    (v u e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (i : Fin Q.time.slabCount) (x : {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let rep := oneDimRadauTrialContinuousRepresentative domain roots tEnd Q p k
    rep e = rep v - rep u →
    oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k v i x -
      oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i x =
      oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k e i x := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro rep hrep
  let J := fun w => oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k w i x
  let L := oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) x
  have h := fun w => (oneDimRadauFaceJumpOnSlab_existsUnique_internal domain roots tEnd Q p k w i x).choose_spec.1
  apply Lp.ext
  filter_upwards [h v,h u,h e,Lp.coeFn_sub (J v) (J u),ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))] with t hv hu he hsub ht
  obtain ⟨vₜ,hvₜ,hvJ⟩ := hv ht
  obtain ⟨uₜ,huₜ,huJ⟩ := hu ht
  obtain ⟨eₜ,heₜ,heJ⟩ := he ht
  have hval : eₜ = vₜ-uₜ := Subtype.ext <| heₜ.trans ((congrArg (fun c => c ⟨t,oneDimSlab_mem_global_internal Q i ⟨t,ht⟩⟩) hrep).trans (congrArg₂ (·-·) hvₜ.symm huₜ.symm))
  change (J v - J u) t = J e t
  change J v t = L vₜ at hvJ
  change J u t = L uₜ at huJ
  change J e t = L eₜ at heJ
  rw [hsub,Pi.sub_apply,hvJ,huJ,heJ,hval,map_sub]

end SpaceTimeOptimality.Optimality
