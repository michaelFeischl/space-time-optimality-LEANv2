module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFaceJumpOnSlabInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength

/-! Physical time polynomials and their projected endpoint energies for the zero-load
residual and the signed interior-face jump of an actual trial. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) (i : Fin Q.time.slabCount)

/-- The physical time polynomial of the trial with coefficients in the actual slab FE space. -/
noncomputable def oneDimRadauSlabFEPolynomialInternal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    PolynomialModule ℝ (oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
  let S := oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)
  have he := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose_spec.1
  have hc : ∀ n, P.coeff n ∈ S := by
    apply heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal S P
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ)
    intro t ht
    change PolynomialModule.eval t P ∈ (oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i) : Set _)
    rw [oneDimConformingFESpaceSubmodule_coe]
    exact he.2.1 t ⟨ht.1,ht.2.le⟩
  exact .ofCoeff ℝ {
    support := P.coeff.support
    toFun := fun n => ⟨P.coeff n,hc n⟩
    mem_support_toFun := by
      intro n
      rw [Finsupp.mem_support_iff]
      exact ⟨fun h e => h (congrArg (fun w : S => w.val) e), fun h e => h (Subtype.ext e)⟩ }

/-- Both the degree and all values agree with the actual chosen trial polynomial. -/
theorem oneDimRadauSlabFEPolynomial_spec_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    (∀ n, k.val < n → W.coeff n = 0) ∧
    ∀ t : ℝ, (PolynomialModule.eval t W).val = PolynomialModule.eval t P := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W P
  let S := oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)
  have hm : PolynomialModule.map ℝ S.subtype W = P := by
    apply PolynomialModule.coeff_injective
    ext n
    rfl
  refine ⟨fun n hn => Subtype.ext
    ((oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose_spec.1.1 n hn),?_⟩
  intro t
  rw [← hm]
  exact (PolynomialModule.eval_map ℝ S.subtype W t).symm

/-- At the physical right cut the slab polynomial takes the continuous trial value,
which belongs to the reduced mesh, including on the last slab. -/
theorem oneDimRadauSlabFEPolynomial_right_mem_reduced_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let b := Q.time.cut i.succ
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let hb := oneDimSlab_mem_global_internal Q i ⟨b,Q.time.cut_strictMono i.castSucc_lt_succ,le_rfl⟩
    (PolynomialModule.eval b W).val =
      oneDimRadauTrialContinuousRepresentative domain roots tEnd Q p k u ⟨b,hb⟩ ∧
    (PolynomialModule.eval b W).val ∈ oneDimConformingFESpace domain roots p (Q.reducedSpatial i) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro b W hb
  have hrep := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose_spec.1.2.2
  have hv := ((oneDimRadauSlabFEPolynomial_spec_internal domain roots tEnd Q p k u i).2 b).trans
    (hrep b ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩ hb).symm
  obtain ⟨f, ⟨hf,hr⟩,_⟩ := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal domain roots tEnd Q p k u
  rw [(oneDimRadauTrialContinuousRepresentative_iff domain roots tEnd Q p k u f).mpr hf] at hr
  exact ⟨hv,hv ▸ hr i⟩

variable (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- The actual zero-load volume residual is the time polynomial Δu − ∂ₜu on the
physical prism. Its endpoint uses the same FE slice as its closed-slab representative. -/
theorem oneDimZeroLoadPrismResidual_polynomial_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let A := oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T
    let B := (oneDimCellL2RestrictionInternal (Q.spatial i) T).comp
      (spatialH10ValueContinuousInternal ⟨1,by decide⟩ domain.openDomain)
    ∃ F : PolynomialModule ℝ (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)),
      (∀ n, k.val < n → F.coeff n = 0) ∧
      heatPolynomialModule_evalLp_Ioc_internal (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) F = oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T 0 ∧
      ∀ t, PolynomialModule.eval t F =
        A (PolynomialModule.eval t W) - B (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W P A B
  let D := heatPolynomialModuleDerivativeInternal P
  let F := PolynomialModule.map ℝ A.toLinearMap W - PolynomialModule.map ℝ B.toLinearMap D
  have hW := oneDimRadauSlabFEPolynomial_spec_internal domain roots tEnd Q p k u i
  have hP := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose_spec.1
  have hval (t : ℝ) : PolynomialModule.eval t F = A (PolynomialModule.eval t W) - B (PolynomialModule.eval t D) := by
    exact (map_sub (PolynomialModule.eval t) _ _).trans (congrArg₂ (· - ·)
      (PolynomialModule.eval_map ℝ A.toLinearMap W t) (PolynomialModule.eval_map ℝ B.toLinearMap D t))
  refine ⟨F,?_,?_,hval⟩
  · intro n hn
    change A (W.coeff n) - B (D.coeff n) = 0
    have hD := heatPolynomialModuleDerivative_coeff_eq_zero P k.val (fun m hm => hP.1 m (by omega)) n hn
    rw [hW.1 n hn,show D.coeff n = 0 from hD,map_zero,map_zero,sub_zero]
  · let μ := volume.restrict (Q.time.slab i)
    let ν := volume.restrict (Ioo 0 tEnd.val)
    have hμ : μ ≤ ν := by
      change volume.restrict (Ioc _ _) ≤ _
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i
    have hz := (Lp.coeFn_zero (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 ν).filter_mono (ae_mono hμ)
    apply Lp.ext
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal F _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp,
      oneDimRadauPrismResidualInternal_ae domain roots tEnd Q p k u i T 0, hz,
      ae_restrict_mem (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))]
      with t hF hR hzero ht
    obtain ⟨w,hw,he⟩ := hR ht
    have hw' : w = PolynomialModule.eval t W := Subtype.ext
      ((hw.trans (hP.2.2 t ⟨ht.1.le,ht.2⟩ _)).trans (hW.2 t).symm)
    subst w
    apply hF.trans
    apply Eq.trans (hval t)
    apply Eq.trans _ he.symm
    change oneDimFECellLaplacianLpInternal _ _ _ _ _ _ _ - _ =
      oneDimCellL2RestrictionInternal (Q.spatial i) T ((0 : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 ν) t) - _ + _
    rw [hzero,Pi.zero_apply,map_zero,zero_sub]
    exact sub_eq_neg_add _ _

/-- The exact endpoint-complement squared norm of the zero-load element residual. -/
theorem oneDimZeroLoadPrismResidual_endpoint_energy_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let b := Q.time.cut i.succ
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let A := oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T
    let B := (oneDimCellL2RestrictionInternal (Q.spatial i) T).comp
      (spatialH10ValueContinuousInternal ⟨1,by decide⟩ domain.openDomain)
    ‖Q.time.endpointComplementProjection i k.val _ (oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T 0)‖^2 =
      Q.time.slabLength i / ((k.val:ℝ)+1)^2 *
        ‖A (PolynomialModule.eval b W) - B (PolynomialModule.eval b (heatPolynomialModuleDerivativeInternal P))‖^2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro b W P A B
  let hs := oneDimZeroLoadPrismResidual_polynomial_internal domain roots tEnd Q p k u i T
  let F := hs.choose
  have hF := hs.choose_spec.1
  have hLp := hs.choose_spec.2.1
  have he := hs.choose_spec.2.2
  apply Eq.trans (congrArg (fun g => ‖Q.time.endpointComplementProjection i k.val _ g‖^2) hLp.symm)
  have hE := heatEndpointComplementProjection_polynomial_norm_sq_internal (Q.time.cut i.castSucc)
    (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ) k.val F hF
  exact hE.trans (congrArg (fun v => Q.time.slabLength i / ((k.val:ℝ)+1)^2 * ‖v‖^2) (he b))

variable (x : {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates})

/-- The signed face jump is a scalar polynomial with the same temporal degree bound as the trial. -/
theorem oneDimRadauFaceJump_polynomial_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let A := oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) x
    ∃ F : PolynomialModule ℝ ℝ,
      (∀ n, k.val < n → F.coeff n = 0) ∧
      heatPolynomialModule_evalLp_Ioc_internal (Q.time.cut i.castSucc) (Q.time.cut i.succ)
        (Q.time.cut_strictMono i.castSucc_lt_succ) F = oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i x ∧
      ∀ t, PolynomialModule.eval t F = A (PolynomialModule.eval t W) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W A
  let F := PolynomialModule.map ℝ A.toLinearMap W
  have hW := oneDimRadauSlabFEPolynomial_spec_internal domain roots tEnd Q p k u i
  have hP := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose_spec.1
  have hval (t : ℝ) : PolynomialModule.eval t F = A (PolynomialModule.eval t W) :=
    PolynomialModule.eval_map ℝ A.toLinearMap W t
  refine ⟨F,?_,?_,hval⟩
  · intro n hn
    change A (W.coeff n) = 0
    rw [hW.1 n hn,map_zero]
  · apply Lp.ext
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal F _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp,
      (oneDimRadauFaceJumpOnSlab_existsUnique_internal domain roots tEnd Q p k u i x).choose_spec.1,
      ae_restrict_mem (measurableSet_Ioc (a := Q.time.cut i.castSucc) (b := Q.time.cut i.succ))]
      with t hF hJ ht
    obtain ⟨w,hw,he⟩ := hJ ht
    have hw' : w = PolynomialModule.eval t W := Subtype.ext
      ((hw.trans (hP.2.2 t ⟨ht.1.le,ht.2⟩ _)).trans (hW.2 t).symm)
    subst w
    exact hF.trans ((hval t).trans he.symm)

/-- The projected squared face-jump energy evaluates the actual signed jump at the right cut. -/
theorem oneDimRadauFaceJump_endpoint_energy_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let b := Q.time.cut i.succ
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let A := oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) x
    ‖Q.time.endpointComplementProjection i k.val ℝ (oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i x)‖^2 =
      Q.time.slabLength i / ((k.val:ℝ)+1)^2 * ‖A (PolynomialModule.eval b W)‖^2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro b W A
  let hs := oneDimRadauFaceJump_polynomial_internal domain roots tEnd Q p k u i x
  let F := hs.choose
  have hF := hs.choose_spec.1
  have hLp := hs.choose_spec.2.1
  have he := hs.choose_spec.2.2
  apply Eq.trans (congrArg (fun g => ‖Q.time.endpointComplementProjection i k.val _ g‖^2) hLp.symm)
  have hE := heatEndpointComplementProjection_polynomial_norm_sq_internal (Q.time.cut i.castSucc)
    (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ) k.val F hF
  exact hE.trans (congrArg (fun v => Q.time.slabLength i / ((k.val:ℝ)+1)^2 * ‖v‖^2) (he b))

end SpaceTimeOptimality.Optimality
